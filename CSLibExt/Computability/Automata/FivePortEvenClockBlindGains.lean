/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Off-diagonal correlations at the ports of a closed sign clock -/

@[expose] public section
namespace PortClock

/-- **Pair readout formula.** For real $g,h,x,y$ the readout is $gh(x+y)/(1+xy)$.

Read probabilistically: if the two directed arcs have independent sign products with means
$x,y$, one conditions on their product being positive, and each port has an independent read
gain $g$ or $h$, then the off-diagonal readout is this value; the module proves statements about
the formula, not this model. In that reading, arc means lie strictly between zero and one, and
a zero-length arc has product one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The conditioned clock readout is local. Defined here. -/
noncomputable def probe (g h x y : ℝ) := g*h*(x+y)/(1+x*y)

/-- **Four cyclic ports reveal their crossing matching without knowing their gains.**
The intervening arc means $a,b,c,d$ lie strictly between zero and one and
the four named gains are positive. Among the three products of readouts
on disjoint pairs of ports, the product for the two crossing chords is
strictly smaller than either noncrossing product. Any unreported sites
inside an arc are represented by its aggregate mean.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state order in a cycle. The gain-blind quartet comparison is local. Proved here. -/
theorem crossing (a b c d g h k l : ℝ) (inside : ∀ x ∈ [a, b, c, d], 0 < x ∧ x < 1)
    (gains : ∀ x ∈ [g, h, k, l], 0 < x) :
    let z:=probe g k (a*b) (c*d)*probe h l (b*c) (d*a)
    z<probe g h a (b*c*d)*probe k l c (d*a*b) ∧ z<probe h k b (c*d*a)*probe l g d (a*b*c) := by
  intro z; have A:=inside a (by simp); have B:=inside b (by simp)
  have C:=inside c (by simp); have D:=inside d (by simp)
  have G:=gains g (by simp); have H:=gains h (by simp); have K:=gains k (by simp)
  have L:=gains l (by simp)
  have aa:=A.1; have bb:=B.1; have cc:=C.1; have dd:=D.1
  let den:=1+a*b*c*d; have pos : 0<den := by dsimp [den]; positivity
  have common (u v x y : ℝ) (e : x*y=a*b*c*d) : probe u v x y=u*v*(x+y)/den := by simp [probe,den,e]
  dsimp [z]; rw [common g k _ _ (by ring),common h l _ _ (by ring),common g h _ _ (by ring),
    common k l _ _ (by ring),common h k _ _ (by ring),common l g _ _ (by ring)]
  have f (x : ℝ) (p : 0<x ∧ x<1) : 0<1-x^2 := by
    nlinarith [mul_pos (sub_pos.mpr p.2) (by linarith : 0<1+x)]
  constructor
  · field_simp; nlinarith only [show 0<a*c*(1-b^2)*(1-d^2) by have:=f b B; have:=f d D; positivity]
  · field_simp; nlinarith only [show 0<b*d*(1-a^2)*(1-c^2) by have:=f a A; have:=f c C; positivity]

private noncomputable def leftCoef (x y : ℝ) := x*(1-y^2)/(1-(x*y)^2)
private noncomputable def rightCoef (x y : ℝ) := leftCoef y x

private theorem coefficients (x y : ℝ) (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    let A:=leftCoef x y; let B:=rightCoef x y
    0<A ∧ 0<B ∧ A+B<1 ∧ x=A+B*(x*y) ∧ y=B+A*(x*y) := by
  have P:=(mul_lt_of_lt_one_right hx.1 hy.2).trans hx.2; have m:=mul_pos hx.1 hy.1
  have den : 0<1-(x*y)^2 := by nlinarith [mul_pos (sub_pos.mpr P) (by linarith : 0<1+x*y)]
  have px : 0<1-x^2 := by
    nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith : 0<1+x)]
  have py : 0<1-y^2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (by linarith : 0<1+y)]
  dsimp only [leftCoef,rightCoef]; simp only [mul_comm y x]
  refine ⟨div_pos (mul_pos hx.1 py) den,div_pos (mul_pos hy.1 px) den,?_,?_,?_⟩
  · rw [←add_div,div_lt_one den]
    nlinarith only [mul_pos (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)) (sub_pos.mpr P)]
  · rw [div_mul_eq_mul_div,←add_div]; apply (eq_div_iff den.ne').mpr; ring
  · rw [div_mul_eq_mul_div,←add_div]; apply (eq_div_iff den.ne').mpr; ring

private theorem recur (x y p q g l r v : ℝ) (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (pp : 0 < p) (qp : 0 < q) (lp : 0 < l) (rp : 0 < r) :
    probe g v (y*p) (x*q)=g/l*leftCoef x y*probe l v (x*y*p) q+
      g/r*rightCoef x y*probe r v p (q*x*y) := by
  obtain ⟨_,_,_,ex,ey⟩:=coefficients x y hx hy
  have key : y*p+x*q=leftCoef x y*(x*y*p+q)+rightCoef x y*(p+q*x*y) := by
    linear_combination q*ex+p*ey
  have xx:=hx.1; have yy:=hy.1
  have den : 0<1+x*y*p*q := by positivity
  dsimp only [probe]; rw [show (y*p)*(x*q)=x*y*p*q by ring,show p*(q*x*y)=x*y*p*q by ring,key]
  field_simp

/-- **The one- and two-arc tables are the off-diagonal observations around five ports.**
Starting at index $i$ on a periodic five-port ordering, the short table
compares it to the next port and the long table to the port after that.
Successive arc products determine the two complementary means. The port
gains multiply separately at the two ends; no diagonal self-read is given.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic cyclic updates. The two observation tables are local. Defined here. -/
noncomputable def tables (a g : ℕ → ℝ) (i : ℕ) : ℝ × ℝ :=
  (probe (g i) (g (i+1)) (a i) (a (i+1)*a (i+2)*a (i+3)*a (i+4)),
   probe (g i) (g (i+2)) (a i*a (i+1)) (a (i+2)*a (i+3)*a (i+4)))

private theorem linear {x y X Y a b c d : ℝ} (one : x * a + y * b = X * a + Y * b)
    (two : x * c + y * d = X * c + Y * d) (minor : a * d ≠ b * c) : x=X ∧ y=Y := by
  have u : (x-X)*(a*d-b*c)=0 := by linear_combination d*one-b*two
  have v : (y-Y)*(a*d-b*c)=0 := by linear_combination a*two-c*one
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr minor)),
    sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right (sub_ne_zero.mpr minor))⟩

private def rot5 {K : Type*} (x : ℕ → K) := ∀ i,x (i+5)=x i

private noncomputable def A (a g : ℕ → ℝ) i := g (i+1)/g i*leftCoef (a i) (a (i+1))
private noncomputable def B (a g : ℕ → ℝ) i := g (i+1)/g (i+2)*rightCoef (a i) (a (i+1))

private theorem chart (a g : ℕ → ℝ) (period : rot5 a) (gp : rot5 g) (ins : ∀ i, 0 < a i ∧ a i < 1)
    (gain : ∀ i, 0 < g i) (i : ℕ) :
    let e:=fun j => (tables a g j).1; let s:=fun j => (tables a g j).2
    e (i+1)=A a g i*s i+B a g i*(g (i+2))^2 ∧
      s (i+1)=A a g i*s (i+3)+B a g i*e (i+2) ∧
      s (i+4)=A a g i*e (i+4)+B a g i*s (i+2) ∧ s (i+3)*s (i+2)<e (i+2)*e (i+4) := by
  intro e s; let x:=a i; let y:=a (i+1); let p:=a (i+2); let q:=a (i+3); let v:=a (i+4)
  have spin (k) : a (i+(k+5))=a (i+k) := by rw [←Nat.add_assoc,period]
  have turn (k) : g (i+(k+5))=g (i+k) := by rw [←Nat.add_assoc,gp]
  have t0:=recur x y 1 (p*q*v) (g (i+1)) (g i) (g (i+2)) (g (i+2)) (ins i) (ins _) (by norm_num)
    (by dsimp [p,q,v]; exact mul_pos (mul_pos (ins _).1 (ins _).1) (ins _).1) (gain _) (gain _)
  have t1:=recur x y p (q*v) (g (i+1)) (g i) (g (i+2)) (g (i+3)) (ins i) (ins _) (ins _).1
    (mul_pos (ins _).1 (ins _).1) (gain _) (gain _)
  have t2:=recur x y (p*q) v (g (i+1)) (g i) (g (i+2)) (g (i+4)) (ins i) (ins _)
    (mul_pos (ins _).1 (ins _).1) (ins _).1 (gain _) (gain _)
  have qt:=(crossing (x*y) p q v (g i) (g (i+2)) (g (i+3)) (g (i+4)) (by
    have hxy:=(mul_lt_of_lt_one_right (ins i).1 (ins (i+1)).2).trans (ins i).2
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> first
    | exact ⟨mul_pos (ins _).1 (ins _).1,hxy⟩
    | exact ins _)
    (by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl <;> exact gain _)).2
  have kpos : 0<1+x*y*p*q*v := by
    have hx : 0<x := (ins i).1; have hy : 0<y := (ins (i+1)).1
    have hp : 0<p := (ins (i+2)).1; have hq : 0<q := (ins (i+3)).1
    have hv : 0<v := (ins (i+4)).1; positivity
  have self (r z : ℝ) (hz : 0<z) : probe r r 1 z=r^2 := by
    dsimp [probe]; rw [one_mul]; field_simp
  have pp : 0<p*q*v*x*y := by
    have hp : 0<p := (ins _).1; have hq : 0<q := (ins _).1; have hv : 0<v := (ins _).1
    have hx : 0<x := (ins _).1; have hy : 0<y := (ins _).1; positivity
  rw [self _ _ pp] at t0
  dsimp only [e,s,tables,A,B]; simp only [Nat.add_assoc,period i,gp i,spin,turn]
  dsimp only [x,y,p,q,v] at t0 t1 t2 qt kpos
  simp only [probe,mul_one] at t0 t1 t2 qt ⊢
  constructor
  · convert t0 using 1; ring_nf
  constructor
  · convert t1 using 1 <;> ring_nf
  constructor
  · convert t2 using 1 <;> ring_nf
  · convert qt using 1 <;> ring_nf

private theorem inverse {x y u v : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hu : 0 < u ∧ u < 1) (hv : 0 < v ∧ v < 1) (A : leftCoef x y = leftCoef u v)
    (B : rightCoef x y = rightCoef u v) : x=u ∧ y=v := by
  obtain ⟨a,b,s,l,r⟩:=coefficients x y hx hy; obtain ⟨_,_,_,L,R⟩:=coefficients u v hu hv
  rw [←A,←B] at L R
  have dx : x-u=rightCoef x y*(x*y-u*v) := by linear_combination l-L
  have dy : y-v=leftCoef x y*(x*y-u*v) := by linear_combination r-R
  have eq : (1-(x*leftCoef x y+v*rightCoef x y))*(x*y-u*v)=0 := by linear_combination x*dy+v*dx
  have nz : 0<1-(x*leftCoef x y+v*rightCoef x y) := by
    nlinarith only [s,mul_pos (sub_pos.mpr hx.2) a,mul_pos (sub_pos.mpr hv.2) b]
  have prod:= (mul_eq_zero.mp eq).resolve_left nz.ne'; exact ⟨by rw [prod,mul_zero] at dx; linarith,
    by rw [prod,mul_zero] at dy; linarith⟩

/-- **Five off-diagonal port tables identify every gain and every arc mean in cyclic order.**
The reference and rival arrays repeat after five named positions. Both have
strictly interior positive arc means and strictly positive, otherwise
unknown port gains. In the same cyclic order all one- and two-arc readings
agree at every start exactly when both entire parameter arrays agree. No
self-correlation, gain normalization, or common reader accuracy is given.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic cycles. The missing-diagonal calibration is local. Proved here. -/
theorem identify (a g b h : ℕ → ℝ) (pa : ∀ i, a (i + 5) = a i) (pg : ∀ i, g (i + 5) = g i)
    (pb : ∀ i, b (i + 5) = b i) (ph : ∀ i, h (i + 5) = h i) (ai : ∀ i, 0 < a i ∧ a i < 1)
    (bi : ∀ i, 0 < b i ∧ b i < 1) (gg : ∀ i, 0 < g i) (hh : ∀ i, 0 < h i) :
    (∀ i,tables a g i=tables b h i) ↔ a=b ∧ g=h := by
  constructor
  · intro obs; have coeff i : A a g i=A b h i ∧ B a g i=B b h i := by
      obtain ⟨_,u,v,k⟩:=chart a g pa pg ai gg i; obtain ⟨_,U,V,_⟩:=chart b h pb ph bi hh i
      simp only [←obs] at U V
      exact linear (u.symm.trans U) (v.symm.trans V) (by linarith only [k])
    have gains : g=h := by
      funext n; have u:=(chart a g pa pg ai gg (n+3)).1; have v:=(chart b h pb ph bi hh (n+3)).1
      rw [←(coeff _).1,←(coeff _).2] at v; simp only [←obs] at v
      have e:=u.symm.trans v; simp only [add_right_inj] at e
      obtain ⟨_,pos,_,_,_⟩:=coefficients (a (n+3)) (a (n+3+1)) (ai _) (ai _)
      have Bpos : 0<B a g (n+3) := mul_pos (div_pos (gg _) (gg _)) pos
      have k:=mul_left_cancel₀ Bpos.ne' e
      rw [show n+3+2=n+5 by omega,pg,ph] at k; nlinarith [gg n,hh n]
    subst h; refine ⟨funext (fun i => ?_),rfl⟩; obtain ⟨x,y⟩:=coeff i
    dsimp only [A] at x; dsimp only [B] at y
    exact (inverse (ai i) (ai (i+1)) (bi i) (bi (i+1))
      (mul_left_cancel₀ (div_pos (gg _) (gg _)).ne' x)
      (mul_left_cancel₀ (div_pos (gg _) (gg _)).ne' y)).1
  · rintro ⟨rfl,rfl⟩ i; rfl

private def cuts (a b c d : Fin 5) := a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
  (((min a c<b ∧ b<max a c) ∧ ¬(min a c<d ∧ d<max a c)) ∨
    ((min a c<d ∧ d<max a c) ∧ ¬(min a c<b ∧ b<max a c)))

private theorem adjacentTest (a c : Fin 5) (ne : a ≠ c) :
    (a+1=c ∨ c+1=a) ↔ ¬∃ b d,cuts a b c d := by
  revert ne; revert c a; unfold cuts; decide

private theorem options : ∀ a b c d : Fin 5, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      cuts a b c d ∨ cuts a c b d ∨ cuts a b d c := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> unfold cuts <;> decide

/-- **The strictly smaller pair products determine the five-port adjacency relation.**
Give each of five named ports its place in a cyclic listing. On every four
distinct ports the product for the crossing matching is strictly smaller
than each of the other two matching products. From the array of
pair measurements alone, two distinct names are neighbors exactly when
they never form a matched pair in such a strict minimum. Thus two listings
explaining the same measurements have the same undirected cycle, with no
choice of origin or orientation required. The strict inequalities are the
ones satisfied by the positive-gain transport model.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named cyclic states. The adjacency readback is local. Proved here. -/
theorem neighbors {I : Type*} (ord : I ≃ Fin 5) (m : I → I → ℝ)
    (quad : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ((min (ord a) (ord c) < ord b ∧ ord b < max (ord a) (ord c)) ↔
        ¬(min (ord a) (ord c) < ord d ∧ ord d < max (ord a) (ord c))) →
        m a c * m b d < m a b * m c d ∧ m a c * m b d < m a d * m b c)
    (i j : I) (ne : i ≠ j) :
    (ord i+1=ord j ∨ ord j+1=ord i) ↔ ¬∃ b d,i≠b ∧ i≠d ∧ j≠b ∧ j≠d ∧ b≠d ∧
      m i j*m b d<m i b*m j d ∧ m i j*m b d<m i d*m b j := by
  classical
  have read (a b c d : I) (cross : cuts (ord a) (ord b) (ord c) (ord d)) :
      m a c*m b d<m a b*m c d ∧ m a c*m b d<m a d*m b c := by
    obtain ⟨ab,ac,ad,bc,bd,cd,z⟩:=cross
    exact quad a b c d (ord.injective.ne_iff.mp ab) (ord.injective.ne_iff.mp ac)
      (ord.injective.ne_iff.mp ad) (ord.injective.ne_iff.mp bc) (ord.injective.ne_iff.mp bd)
      (ord.injective.ne_iff.mp cd) (by tauto)
  rw [adjacentTest _ _ (ord.injective.ne ne)]; apply not_congr; constructor
  · rintro ⟨b,d,cc⟩; let x:=ord.symm b; let y:=ord.symm d
    have c : cuts (ord i) (ord x) (ord j) (ord y) := by simpa [x,y] using cc
    have h:=read i x j y c; exact ⟨x,y,ord.injective.ne_iff.mp c.1,ord.injective.ne_iff.mp c.2.2.1,
      Ne.symm (ord.injective.ne_iff.mp c.2.2.2.1),ord.injective.ne_iff.mp c.2.2.2.2.2.1,
      ord.injective.ne_iff.mp c.2.2.2.2.1,h⟩
  · rintro ⟨b,d,ib,id',jb,jd,bd,smaller,other⟩
    rcases options (ord i) (ord b) (ord j) (ord d) (ord.injective.ne ib) (ord.injective.ne ne)
        (ord.injective.ne id') (ord.injective.ne (Ne.symm jb)) (ord.injective.ne bd)
        (ord.injective.ne jd) with c|c|c
    · exact ⟨_,_,c⟩
    · have h:=(read i j b d c).1; linarith
    · exact ((read i b d j c).2.not_gt other).elim

end PortClock
