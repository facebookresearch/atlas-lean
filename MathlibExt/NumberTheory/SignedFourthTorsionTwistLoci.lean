/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Sqrt
public import Mathlib.Data.Rat.Squarefree
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace EightTwists
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public def A (n d : ℤ) : ℚ := -d*n
public def B (n d : ℤ) : ℚ := d*(n+1)
public def W (n d : ℤ) : WeierstrassCurve ℚ := ⟨0,-(A n d+B n d),0,A n d*B n d,0⟩
public abbrev E (n d : ℤ) := (W n d).toAffine
public def xy {n d : ℤ} : (E n d).Point → Option (ℚ×ℚ) | .zero => none | .some x y _ => some (x,y)
private lemma xyInj {n d : ℤ} : Function.Injective (@xy n d) := by
  rintro (_|⟨x,y,h⟩) (_|⟨u,v,k⟩) e <;> simp_all [xy]
private lemma eqn {n d : ℤ} {x y : ℚ} (h : (E n d).Nonsingular x y) : y^2=x*(x-A n d)*(x-B n
    d) := by
  have e:=(equation_iff ..).mp h.1
  change y^2+0*x*y+0*y=x^3+(-(A n d+B n d))*x^2+(A n d*B n d)*x+0 at e
  linear_combination e
private lemma two {n d : ℤ} (Q : (E n d).Point) (h : 2 • Q = 0) :
    xy Q∈({none,some (0,0),some (A n d,0),some (B n d,0)}:Finset (Option (ℚ×ℚ))) := by
  cases Q with
  | zero => simp [xy]
  | some x y q =>
    have yy : y=0 := by
      by_contra z; have ny : y≠(E n d).negY x y := by
        change y≠ -y-0*x-0; intro e; exact z (by linear_combination e/2)
      rw [two_nsmul,Point.add_self_of_Y_ne ny] at h; exact Point.some_ne_zero _ h
    have e:=eqn q; rw [yy] at e
    have r : x*(x-A n d)*(x-B n d)=0 := by linear_combination -e
    simp only [mul_eq_zero,sub_eq_zero] at r; rcases r with (p|p)|p <;> simp [xy,p,yy]
private lemma squareAt (r s t x y m : ℚ) (nz : y ≠ 0) (e : y ^ 2 = (x - r) * (x - s) * (x - t))
    (sl : m * (2 * y) = 3 * x ^ 2 - 2 * (r + s + t) * x + r * s + r * t + s * t) : IsSquare
      (m ^ 2 + s + t - 2 * x) := by
  refine ⟨((x-r)^2-(r-s)*(r-t))/(2*y),?_⟩; field_simp
  linear_combination (m*(2*y)+(3*x^2-2*(r+s+t)*x+r*s+r*t+s*t))*sl+4*(s+t-2*x)*e
private def ok (n d : ℤ) : Option (ℚ×ℚ) → Prop
  | none => True
  | some (x,_) => IsSquare x ∧ IsSquare (x-A n d) ∧ IsSquare (x-B n d)
private instance decOK (n d : ℤ) (z : Option (ℚ × ℚ)) : Decidable (ok n d z) := by
  cases z with
  | none => exact isTrue trivial
  | some v =>
    change Decidable (IsSquare v.1 ∧ IsSquare (v.1-A n d) ∧ IsSquare (v.1-B n d))
    infer_instance
private lemma doubleOK {n d : ℤ} (P : (E n d).Point) : ok n d (xy (2 • P)) := by
  cases P with
  | zero => trivial
  | some x y h =>
    let a:=A n d; let b:=B n d; let m := (E n d).slope x x y y
    rw [two_nsmul]; by_cases z : y=0
    · rw [Point.add_self_of_Y_eq (show y=(E n d).negY x y by simp [negY,W,z])]; trivial
    · have ny : y≠(E n d).negY x y := by
        change y≠ -y-0*x-0; intro e; exact z (by linear_combination e/2)
      rw [Point.add_self_of_Y_ne ny]
      have he : y^2=x*(x-a)*(x-b) := eqn h
      have sl : m*(2*y)=3*x^2-2*(a+b)*x+a*b := by
        dsimp [m]; rw [slope_of_Y_ne rfl ny]
        change (3*x^2+2*(-(a+b))*x+(a*b)-0*y)/(y-(-y-0*x-0))*(2*y)=_
        rw [show y-(-y-0*x-0)=2*y by ring,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) z)]; ring
      have ax : (E n d).addX x x m=m^2+a+b-2*x := by change m^2+0*m-(-(a+b))-x-x=_; ring
      change IsSquare ((E n d).addX x x m) ∧ IsSquare ((E n d).addX x x m-a) ∧ IsSquare
        ((E n d).addX x x m-b)
      rw [ax]; refine ⟨?_,?_,?_⟩
      · exact squareAt 0 a b x y m z (by linear_combination he) (by linear_combination sl)
      · have w := squareAt a 0 b x y m z (by linear_combination he) (by linear_combination sl)
        convert w using 1; ring
      · have w := squareAt b 0 a x y m z (by linear_combination he) (by linear_combination sl)
        convert w using 1; ring
private lemma divs {d m : ℤ} (h : Squarefree d) (nz : d ≠ 0) (s : IsSquare (d * m)) : d∣m := by
  obtain ⟨r,er⟩ := s
  have dv : d∣r^2 := ⟨m,by rw [sq,←er]⟩
  obtain ⟨u,eu⟩ := (h.dvd_pow_iff_dvd (by decide : 2≠0)).mp dv
  refine ⟨u^2,mul_left_cancel₀ nz ?_⟩; rw [er,eu]; ring
public def ns : Fin 8→ℤ := ![4,24,144,840,4900,28560,166464,970224]
public def ds : Fin 8→ℤ := ![-1,1,-1,1,-1,1,-1,1]
private lemma enumerate (n d : ℤ) (hn : 1 ≤ n) (hi : n ≤ 1000000) (h : IsSquare (2 * n + 1))
    (t : (d = 1 ∧ IsSquare (n + 1)) ∨ (d = -1 ∧ IsSquare n)) : ∃ i,n=ns i ∧ d=ds i := by
  obtain ⟨v,hv⟩ := h; let c:=v.natAbs
  have est : 2*n+1=(c:ℤ)^2 := by rw [hv]; dsimp [c]; rw [Int.natCast_natAbs,sq,abs_mul_abs_self]
  have up : c<1415 := by
    by_contra! ge; have z : (1415:ℤ)≤c := by exact_mod_cast ge
    nlinarith [sq_nonneg ((c:ℤ)-1415)]
  have sm : n=((c:ℤ)^2-1)/2 := by omega
  have cls : ∀ j : Fin 1415,let k:ℤ:=((j.val:ℤ)^2-1)/2; 1≤k → 2*k+1=(j.val:ℤ)^2 →
      ((IsSquare (k+1) → ∃ i,k=ns i ∧ (1:ℤ)=ds i) ∧ (IsSquare k → ∃ i,k=ns i ∧ (-1:ℤ)=ds i)) := by
        decide +kernel
  have q := cls ⟨c,up⟩; dsimp only at q; rw [←sm] at q
  rcases t with ⟨rfl,z⟩|⟨rfl,z⟩
  · exact (q hn est).1 z
  · exact (q hn est).2 z
private lemma force (n d : ℤ) (hn : 1 ≤ n) (hi : n ≤ 1000000) (sd : Squarefree d) (nz : d ≠ 0)
    (P : (E n d).Point) (ord : addOrderOf P = 4) : ∃ i, n = ns i ∧ d = ds i := by
  have ne : 2 • P≠0 := by
    intro e; have h:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr e; rw [ord] at h
    exact (by decide : ¬4∣2) h
  have killed : 2 • (2 • P)=0 := by
    rw [←mul_nsmul,show 2*2=addOrderOf P by omega,addOrderOf_nsmul_eq_zero]
  have twoC:=two _ killed; have okC:=doubleOK P
  have nq : xy (2 • P)≠none := fun e => ne (xyInj (show xy (2 • P)=xy (0:(E n d).Point) from e))
  simp only [Finset.mem_insert,Finset.mem_singleton] at twoC
  have nonneg {x : ℚ} (h : IsSquare x) : 0≤x := by obtain ⟨r,rfl⟩:=h; exact mul_self_nonneg r
  have nzQ : (d:ℚ)≠0 := by exact_mod_cast nz
  have npos : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
  rcases lt_or_gt_of_ne nz with neg|pos
  · have da : 0<A n d := by
      dsimp [A]; have dn : 0< -(d:ℚ) := by exact_mod_cast (by omega : 0< -d)
      exact mul_pos dn npos
    have db : B n d<0 := by
      dsimp [B]; exact mul_neg_of_neg_of_pos (by exact_mod_cast neg) (by linarith)
    rcases twoC with c|c|c|c
    · exact False.elim (nq c)
    · rw [c] at okC; exact False.elim ((not_le_of_gt da) (by linarith only [nonneg okC.2.1]))
    · rw [c] at okC
      have m1 : IsSquare ((-d)*n) := Rat.isSquare_intCast_iff.mp (by push_cast; exact okC.1)
      have m2 : IsSquare ((-d)*(2*n+1)) := by
        apply Rat.isSquare_intCast_iff.mp; push_cast; convert okC.2.2 using 1; unfold A B; ring
      have sqn : Squarefree (-d) := by
        apply Int.squarefree_natAbs.mp; rw [Int.natAbs_neg]; exact Int.squarefree_natAbs.mpr sd
      have d1:=divs sqn (neg_ne_zero.mpr nz) m1; have d2:=divs sqn (neg_ne_zero.mpr nz) m2
      have un : -d∣1 := by convert dvd_sub d2 (dvd_mul_of_dvd_right d1 2) using 1; ring
      have eq : d= -1 := by have u:=Int.natAbs_dvd_natAbs.mpr un; have q:=Nat.dvd_one.mp u; omega
      subst d; apply enumerate n (-1) hn hi (by simpa using m2)
      exact Or.inr ⟨rfl,by simpa using m1⟩
    · rw [c] at okC; exact False.elim ((not_le_of_gt db) (nonneg okC.1))
  · have da : A n d<0 := by
      dsimp [A]; exact mul_neg_of_neg_of_pos (by exact_mod_cast (by omega : -d<0)) npos
    have db : 0<B n d := by dsimp [B]; exact mul_pos (by exact_mod_cast pos) (by linarith)
    rcases twoC with c|c|c|c
    · exact False.elim (nq c)
    · rw [c] at okC; exact False.elim ((not_le_of_gt db) (by linarith only [nonneg okC.2.2]))
    · rw [c] at okC; exact False.elim ((not_le_of_gt da) (nonneg okC.1))
    · rw [c] at okC
      have m1 : IsSquare (d*(n+1)) := Rat.isSquare_intCast_iff.mp (by push_cast; exact okC.1)
      have m2 : IsSquare (d*(2*n+1)) := by
        apply Rat.isSquare_intCast_iff.mp; push_cast; convert okC.2.1 using 1; unfold A B; ring
      have d1:=divs sd nz m1; have d2:=divs sd nz m2
      have un : d∣1 := by convert dvd_sub (dvd_mul_of_dvd_right d1 2) d2 using 1; ring
      have eq : d=1 := by have u:=Int.natAbs_dvd_natAbs.mpr un; have q:=Nat.dvd_one.mp u; omega
      subst d; apply enumerate n 1 hn hi (by simpa using m2); exact Or.inl ⟨rfl,by simpa using m1⟩
public def q : Fin 8→ℤ := ![2,5,12,29,70,169,408,985]
public def k : Fin 8→ℤ := ![3,7,17,41,99,239,577,1393]
public abbrev curve (i : Fin 8) := E (ns i) (ds i)
private local instance smooth (i : Fin 8) : (curve i).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr ((by decide +kernel : ∀ i : Fin 8,(curve i).Δ≠0) i))
public def coords (i : Fin 8) (j : Fin 4) : ℚ×ℚ :=
  let s:ℚ:=q i; let t:ℚ:=k i; let z:=if j.val<2 then s else -s; let e:=s^2
  (e+z*t,(if j.val%2=0 then 1 else -1)*z*t*(z+t))
private def pt (i : Fin 8) (x y : ℚ)
    (h : y ^ 2 = x * (x - A (ns i) (ds i)) * (x - B (ns i) (ds i))) :
    (curve i).Point :=
  .some x y (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by
    let a:=A (ns i) (ds i); let b:=B (ns i) (ds i); change y^2+0*x*y+0*y=x^3+(-(a+b))*x^2+(a*b)*x+0
    change y^2=x*(x-a)*(x-b) at h; linear_combination h)))
public def candidate (i : Fin 8) (j : Fin 4) := pt i (coords i j).1 (coords i j).2
    ((by decide +kernel : ∀ (i : Fin 8) (j : Fin 4),(coords i j).2^2=(coords i j).1*((coords
      i j).1-A (ns i) (ds i))*((coords i j).1-B (ns i) (ds i))) i j)
private lemma ordC (i : Fin 8) (j : Fin 4) : addOrderOf (candidate i j)=4 := by
  apply (addOrderOf_eq_iff (by decide : 0<4)).mpr
  refine ⟨(by decide +kernel : ∀ i j,4 • candidate i j=0) i j,?_⟩
  exact fun n hn h => (by decide +kernel : ∀ i j (m : Fin 4),0<m → m.val • candidate i j≠0) i
    j ⟨n,hn⟩ h
private lemma complete (i : Fin 8) (P : (curve i).Point) : addOrderOf P=4 ↔ ∃ j,P=candidate i
    j := by
  constructor
  · intro hp; have ne : 2 • P≠0 := by
      intro e; have z:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr e; rw [hp] at z
      exact (by decide : ¬4∣2) z
    have h : 2 • (2 • P)=0 := by
      rw [←mul_nsmul,show 2*2=addOrderOf P by omega,addOrderOf_nsmul_eq_zero]
    let ker : Finset (Option (ℚ×ℚ)) := {none,some (0,0),some (A (ns i) (ds i),0),some (B
      (ns i) (ds i),0)}
    have r : xy (2 • P)∈ker := two _ h
    have nn : xy (2 • P)≠none := fun eq => ne (xyInj (show xy (2 • P)=xy (0:(curve i).Point)
      from eq))
    have calcE : ∀ (j : Fin 8),∀ z∈({none,some (0,0),some (A (ns j) (ds j),0),some (B (ns j)
      (ds j),0)}:Finset (Option (ℚ×ℚ))), z≠none → ok (ns j) (ds j) z → z=xy (2 • candidate j
        0) := by
      decide +kernel
    have eq := xyInj (calcE i _ r nn (doubleOK P)); let U:=P-candidate i 0
    have zero : 2 • U=0 := by dsimp [U]; rw [nsmul_sub,eq,sub_self]
    have rr:=two _ zero
    have sur : ∀ j : Fin 8,∀ z∈({none,some (0,0),some (A (ns j) (ds j),0),some (B (ns j)
      (ds j),0)}:Finset (Option (ℚ×ℚ))),∃ l,z=xy (candidate j l-candidate j 0) := by decide +kernel
    obtain ⟨l,el⟩:=sur i _ rr; exact ⟨l,sub_left_inj.mp (xyInj el)⟩
  · rintro ⟨j,rfl⟩; exact ordC i j
end
end EightTwists
open EightTwists

/-- **Eight fourth-torsion twists in a million split cubic fibers.**
For Y²=X(X+dn)(X−d(n+1)) let 1≤n≤10⁶ and d be any nonzero squarefree integer. Rational
points of order four exist exactly for (n,d)=(4,−1),(24,1),(144,−1),(840,1),(4900,−1),
(28560,1),(166464,−1),(970224,1). There is no bound on |d|. The abscissa of a double
differs from each root by a square, so only the greatest root e can occur as its nonzero
double of order two. The two required squares and their coprimality after division by |d|
force |d|=1. For d=1, e=n+1=q²; for d=−1, e=n=q². In both cases 2n+1=k² with positive
q,k and k≤1414. There are exactly four points of order four on each surviving curve:
(e+qk,±qk(q+k)) and (e−qk,±qk(k−q)), all doubling to (e,0).

Source: A. Silverberg, *The distribution of ranks in families of quadratic twists of elliptic
  curves*,
[pp. 4–5, equation (1)](https://webapps.math.uci.edu/~asilverb/bibliography/rkdist.pdf#page=4). -/
public theorem eight_fourth_torsion_twists_in_a_million_split_cubic_fibers :
    (∀ n d : ℤ,1≤n → n≤1000000 → Squarefree d → d≠0 → ((∃ P : (E n d).Point,addOrderOf P=4) ↔
      ∃ i,n=ns i ∧ d=ds i)) ∧
    (∀ i (P : (curve i).Point),addOrderOf P=4 ↔ ∃ j,P=candidate i j) ∧
    (∀ i,Function.Injective (candidate i)) ∧ (∀ i j,xy (2 • candidate i j)=some ((q i:ℚ)^2,0)) := by
  refine ⟨?_,complete,?_,by decide +kernel⟩
  · intro n d hn hi sd nz; constructor
    · rintro ⟨P,h⟩; exact force n d hn hi sd nz P h
    · rintro ⟨i,rfl,rfl⟩; exact ⟨candidate i 0,ordC ..⟩
  · exact fun i => (by decide +kernel : ∀ i j l,candidate i j=candidate i l → j=l) i
end MetaMathlibExt
