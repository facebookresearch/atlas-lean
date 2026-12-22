/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.QuadraticAlgebra
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FourteenNorm

private abbrev K := QuadraticAlgebra ℚ 14 0
private def norm (x y : ℚ) := x^2-14*y^2
private def good (x y : ℚ) := ∃ a b : ℤ, |norm (x-a) (y-b)|<6/5
private lemma shift (x y : ℚ) (h k : ℤ) : good (x+h) (y+k) ↔ good x y := by
  constructor
  · rintro ⟨a,b,H⟩; use a-h,b-k; convert H using 3 <;> push_cast <;> ring
  · rintro ⟨a,b,H⟩; use a+h,b+k; convert H using 3 <;> push_cast <;> ring
private lemma absGood (x y : ℚ) : good |x| |y| → good x y := by
  rintro ⟨a,b,h⟩
  have e (x : ℚ) (a : ℤ) : ∃ u : ℤ, (x-u)^2=(|x|-a)^2 := by
    rcases le_total 0 x with pos|neg
    · use a; rw [abs_of_nonneg pos]
    · use -a; rw [abs_of_nonpos neg]; push_cast; ring
  obtain ⟨u,hu⟩ := e x a; obtain ⟨v,hv⟩ := e y b; use u,v; simpa only [norm,hu,hv] using h
private def low (a b : ℚ) : ℚ := if 0≤a then a^2 else if b≤0 then b^2 else 0
private def high (a b : ℚ) : ℚ := max (a^2) (b^2)
private lemma squareBound {a t b : ℚ} (ha : a ≤ t) (hb : t ≤ b) :
    low a b≤t^2 ∧ t^2≤high a b := by
  constructor
  · unfold low; split_ifs with h h'
    · exact pow_le_pow_left₀ h ha 2
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0≤ -b-t by linarith)]
    · positivity
  · rcases le_total t 0 with hn|hp
    · apply le_trans _ (le_max_left ..)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0≤ -t-a by linarith)]
    · exact (pow_le_pow_left₀ hp hb 2).trans (le_max_right ..)
private inductive Tile where
  | hit (a b : ℤ)
  | edge
  | four (a b c d : Tile)
private def valid (x y d : ℚ) : Tile → Bool
  | .edge => decide (1/2-1/128≤x ∧ 1/2-1/512≤y)
  | .hit a b => decide (-6/5<low (x-a) (x+d-a)-14*high (y-b) (y+d-b) ∧
      high (x-a) (x+d-a)-14*low (y-b) (y+d-b)<6/5)
  | .four A B C D => valid x y (d/2) A && valid x (y+d/2) (d/2) B &&
      valid (x+d/2) y (d/2) C && valid (x+d/2) (y+d/2) (d/2) D
private lemma cover (T : Tile) (x y d r s : ℚ) (h : valid x y d T = true)
    (a : x ≤ r) (b : r ≤ x + d) (c : y ≤ s) (e : s ≤ y + d) :
    good r s ∨ (1/2-1/128≤r ∧ 1/2-1/512≤s) := by
  induction T generalizing x y d with
  | edge => obtain ⟨hr,hs⟩ := of_decide_eq_true h; exact Or.inr ⟨hr.trans a,hs.trans c⟩
  | hit i j =>
    obtain ⟨hr,hs⟩ := of_decide_eq_true h
    have X := squareBound (sub_le_sub_right a (i:ℚ)) (sub_le_sub_right b (i:ℚ))
    have Y := squareBound (sub_le_sub_right c (j:ℚ)) (sub_le_sub_right e (j:ℚ))
    left; use i,j; rw [abs_lt]; unfold norm; constructor <;> linarith
  | four A B C D iA iB iC iD =>
    simp only [valid,Bool.and_eq_true] at h
    rcases le_total r (x+d/2) with hr|hr <;> rcases le_total s (y+d/2) with hs|hs
    · exact iA x y _ h.1.1.1 a hr c hs
    · exact iB x _ _ h.1.1.2 a hr hs (by linarith)
    · exact iC _ y _ h.1.2 hr (by linarith) c hs
    · exact iD _ _ _ h.2 hr (by linarith) hs (by linarith)
private def certificate : Tile :=
    (Tile.four (.hit (0) (0))
    (Tile.four (.hit (-1) (0))
    (Tile.four
    (Tile.four (.hit (-6) (2)) (.hit (-2) (1)) (.hit (-6) (2)) (.hit (-2) (1))) (.hit (-2) (1))
    (Tile.four
      (.hit (-1) (0)) (.hit (-2) (1)) (.hit (-2) (1)) (.hit (-2) (1))) (.hit (-2) (1)))
      (.hit (-1) (0))
    (Tile.four (.hit (-2) (1)) (.hit (2) (0)) (.hit (-2) (1)) (.hit (2) (0)))) (.hit (0) (0))
    (Tile.four (.hit (-1) (0)) (.hit (2) (0))
    (Tile.four (.hit (-1) (0)) (.hit (-2) (1)) (.hit (0) (0)) (.hit (-2) (1)))
    (Tile.four (.hit (-1) (0)) (.hit (2) (0)) (.hit (-1) (0))
    (Tile.four (.hit (-5) (-1)) (.hit (2) (0)) (.hit (-1) (0))
    (Tile.four (.hit (-5) (-1)) (.hit (6) (-1)) (.hit (-5) (-1))
    (Tile.four (.hit (-5) (-1)) (.hit (6) (-1)) (.hit (-5) (-1))
    (Tile.four (.hit (-5) (-1)) (.hit (51) (-13)) (.hit (-5) (-1))
    (Tile.four (.hit (6) (-1)) .edge (.hit (-5) (-1)) .edge))))))))
private lemma near {x y : ℚ} (X : |x| ≤ 1 / 2) (Y : |y| ≤ 1 / 2) (bad : ¬good x y) :
    1/2-1/128≤|x| ∧ 1/2-1/512≤|y| := by
  have t := cover certificate 0 0 (1/2) |x| |y| (by decide +kernel) (abs_nonneg _)
    (by simpa using X) (abs_nonneg _) (by simpa using Y)
  exact t.resolve_left (fun h => bad (absGood x y h))
private lemma centerNear {r s : ℚ} (X : |r| ≤ 1 / 2) (Y : |s| ≤ 1 / 2)
    (bad : ¬good (1 / 2 + r) (1 / 2 + s)) :
    |r|≤1/128 ∧ |s|≤1/512 := by
  have fold (x : ℚ) (hx : |x|≤1/2) : ∃ i : ℤ, |1/2+x+i|=1/2-|x| := by
    rw [abs_le] at hx; by_cases h : 0≤x
    · use -1
      rw [abs_of_nonneg h,abs_of_nonpos (by push_cast; linarith : 1/2+x+((-1:ℤ):ℚ)≤0)]
      push_cast; ring
    · use 0; push_cast
      rw [add_zero,abs_of_nonpos (le_of_not_ge h),abs_of_nonneg (by linarith)]; ring
  obtain ⟨i,hi⟩ := fold r X; obtain ⟨j,hj⟩ := fold s Y
  have h := near (x:=1/2+r+i) (y:=1/2+s+j) (by rw [hi]; linarith [abs_nonneg r])
    (by rw [hj]; linarith [abs_nonneg s]) (fun H => bad ((shift ..).mp H))
  rw [hi,hj] at h; constructor <;> linarith
private def stepX (e : ℤ) (r s : ℚ) := 15*r+(e:ℚ)*56*s
private def stepY (e : ℤ) (r s : ℚ) := (e:ℚ)*4*r+15*s
private lemma badStep {r s : ℚ} (bad : ¬good (1 / 2 + r) (1 / 2 + s))
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    ¬good (1/2+stepX e r s) (1/2+stepY e r s) := by
  rintro ⟨a,b,h⟩; apply bad
  use 15*a-e*56*b-7+28*e,-e*4*a+15*b-7+2*e
  convert h using 2; rcases he with rfl|rfl <;> simp [norm,stepX,stepY] <;> ring
private lemma grow {r s : ℚ} (X : |r| ≤ 1 / 128) (Y : |s| ≤ 1 / 512)
    (bad : ¬good (1 / 2 + r) (1 / 2 + s)) :
    ∃ r' s' : ℚ, |r'|≤1/128 ∧ |s'|≤1/512 ∧ ¬good (1/2+r') (1/2+s') ∧ 2*(r^2+s^2)≤r'^2+s'^2 := by
  have bn (e : ℤ) (he : e=1 ∨ e= -1) : |stepX e r s|≤1/128 ∧ |stepY e r s|≤1/512 := by
    apply centerNear _ _ (badStep bad e he) <;> rcases he with rfl|rfl <;> rw [abs_le] <;>
      simp [stepX,stepY] <;> rw [abs_le] at X Y <;> constructor <;> linarith
  have total : 4*(r^2+s^2)≤(stepX 1 r s)^2+(stepY 1 r s)^2+
      (stepX (-1) r s)^2+(stepY (-1) r s)^2 := by
    simp [stepX,stepY]; nlinarith [sq_nonneg r,sq_nonneg s]
  by_cases h : 2*(r^2+s^2)≤(stepX 1 r s)^2+(stepY 1 r s)^2
  · exact ⟨_,_,(bn 1 (Or.inl rfl)).1,(bn 1 (Or.inl rfl)).2,badStep bad _ (Or.inl rfl),h⟩
  · exact ⟨_,_,(bn (-1) (Or.inr rfl)).1,(bn (-1) (Or.inr rfl)).2,
      badStep bad _ (Or.inr rfl),by linarith⟩
private lemma rigidity {r s : ℚ} (X : |r| ≤ 1 / 2) (Y : |s| ≤ 1 / 2)
    (bad : ¬good (1 / 2 + r) (1 / 2 + s)) :
    r=0 ∧ s=0 := by
  obtain ⟨x,y⟩ := centerNear X Y bad; let E := r^2+s^2; have he : 0≤E := by dsimp [E]; positivity
  have it (n : ℕ) : ∃ a b : ℚ, |a|≤1/128 ∧ |b|≤1/512 ∧
      ¬good (1/2+a) (1/2+b) ∧ (n+1:ℕ)*E≤a^2+b^2 := by
    induction n with
    | zero => exact ⟨r,s,x,y,bad,by simp [E]⟩
    | succ n ih =>
      obtain ⟨a,b,A,B,h,hE⟩ := ih; obtain ⟨u,v,U,V,k,bd⟩ := grow A B h
      refine ⟨u,v,U,V,k,?_⟩; push_cast at hE ⊢
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) he]
  by_contra H
  have ep : 0<E := by
    apply lt_of_le_of_ne he; intro h; apply H; dsimp [E] at h
    constructor <;> nlinarith [sq_nonneg r,sq_nonneg s]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/E)
  obtain ⟨a,b,A,B,_,h⟩ := it n; have T := (div_lt_iff₀ ep).mp hn
  have z (q : ℚ) (h : |q|≤1/128) : q^2≤1/4 := by
    rw [abs_le] at h
    nlinarith [mul_nonneg (show 0≤1/2+q by linarith) (show 0≤1/2-q by linarith)]
  have za := z a A; have zb := z b (by linarith : |b|≤1/128); push_cast at h; nlinarith

private lemma coset (x y : ℚ) : good x y ∨ ∃ a b : ℤ, x=a+1/2 ∧ y=b+1/2 := by
  by_cases g : good x y
  · exact Or.inl g
  right; let a := ⌊x⌋; let b := ⌊y⌋; let r := x-a-1/2; let s := y-b-1/2
  have frac (v : ℚ) : |v-⌊v⌋-1/2|≤1/2 := by
    rw [abs_le]; have h := Int.floor_le v; have k := Int.lt_floor_add_one v
    constructor <;> linarith
  have bad : ¬good (1/2+r) (1/2+s) := by
    intro h; apply g; convert (shift (1/2+r) (1/2+s) a b).mpr h using 1 <;> dsimp [r,s] <;> ring
  obtain ⟨u,v⟩ := rigidity (frac x) (frac y) bad
  exact ⟨a,b,by change x-(a:ℚ)-1/2=0 at u; linarith only [u],
    by change y-(b:ℚ)-1/2=0 at v; linarith only [v]⟩
private lemma center (a b : ℤ) : 5/4≤|norm (1/2-a) (1/2-b)| := by
  let n := (1-2*a)^2-14*(1-2*b)^2
  have h : 5≤|n| := by
    by_contra! lt; have bd := abs_lt.mp lt
    let i : Fin 9 := ⟨(n+4).toNat,by omega⟩
    have eq : n=(i.val:ℤ)-4 := by dsimp [i]; omega
    have obs := (by decide +kernel : ∀ i : Fin 9,
      (∀ x y : ZMod 8, (1-2*x)^2-14*(1-2*y)^2≠i.val-4) ∨
      (∀ x y : ZMod 7, (1-2*x)^2-14*(1-2*y)^2≠i.val-4)) i
    rcases obs with H|H
    · exact H a b (by exact_mod_cast congrArg (Int.castRingHom (ZMod 8)) eq)
    · exact H a b (by exact_mod_cast congrArg (Int.castRingHom (ZMod 7)) eq)
  have e : (n:ℚ)=4*norm (1/2-a) (1/2-b) := by simp [n,norm]; ring
  have h' : (5:ℚ)≤|(n:ℚ)| := by exact_mod_cast h
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<4)] at h'; linarith
local instance noRoot : Fact (∀ r : ℚ, r^2≠14+0*r) :=
  ⟨fun r h => (by decide +kernel : ¬IsSquare (14:ℕ))
  (Rat.isSquare_natCast_iff.mp ⟨r,by simpa [sq,eq_comm] using h⟩)⟩
local instance fieldFourteen : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
private def integer (a b : ℤ) : K := ⟨a,b⟩
private lemma ints (z : K) : z ∈ integralClosure ℤ K ↔ ∃ a b : ℤ,z=integer a b := by
  let root : K := ⟨0,1⟩
  have hr : root^2=(14:ℤ) := by ext <;> norm_num [root,sq]
  have sf : Squarefree (14:ℤ) := by rw [←Int.squarefree_natAbs]; decide +kernel
  rw [NumberField.mem_integralClosure_iff_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..)
    hr sf (by decide)]
  simp only [show (14:ℤ)%4≠1 by decide,ite_false]
  apply exists_congr; intro a
  apply exists_congr; intro b
  have e : (a:K)+b*root=integer a b := by ext <;> simp [integer,root]
  rw [e]
private lemma err (z : K) (a b : ℤ) : Algebra.norm ℚ (z-integer a b)=norm (z.re-a) (z.im-b) := by
  simp [Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.norm_def,integer,norm]; ring
private def excpt (z : K) : Prop := ∃ a b : ℤ,z.re=a+1/2 ∧ z.im=b+1/2
private lemma allErr (z : K) (ex : excpt z) (a b : ℤ) : 5/4≤|Algebra.norm ℚ (z-integer a b)| := by
  obtain ⟨i,j,X,Y⟩ := ex; rw [err,X,Y]; convert center (a-i) (b-j) using 3 <;> push_cast <;> ring
private lemma att (z : K) (ex : excpt z) : ∃ a b : ℤ,|Algebra.norm ℚ (z-integer a b)|=5/4 := by
  obtain ⟨i,j,X,Y⟩ := ex; use i-1,j; rw [err,X,Y]; push_cast
  rw [show (i:ℚ)+1/2-((i:ℚ)-1)=3/2 by ring,show (j:ℚ)+1/2-j=1/2 by ring]; norm_num [norm]
private lemma ordinary {z : K} (ne : ¬excpt z) :
    ∃ a b : ℤ,|Algebra.norm ℚ (z-integer a b)|<6/5 := by
  obtain ⟨a,b,h⟩ := (coset z.re z.im).resolve_right ne; exact ⟨a,b,(err ..).symm ▸ h⟩
private noncomputable def dist (z : K) (a : integralClosure ℤ K) : ℝ :=
  |((Algebra.norm ℚ (z-a.val):ℚ):ℝ)|
private noncomputable def m (z : K) := sInf (Set.range (dist z))
private lemma dl (z : K) (a : integralClosure ℤ K) : m z≤dist z a := by
  apply csInf_le ⟨0,?_⟩ (Set.mem_range_self a); rintro _ ⟨v,rfl⟩; exact abs_nonneg _
private lemma em (z : K) (ex : excpt z) : m z=5/4 := by
  obtain ⟨a,b,he⟩ := att z ex
  apply le_antisymm
  · exact (dl z ⟨integer a b,(ints _).mpr ⟨a,b,rfl⟩⟩).trans_eq (by
      simpa only [dist,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using
        congrArg (fun q : ℚ => (q:ℝ)) he)
  · apply le_csInf (Set.range_nonempty _) ; rintro _ ⟨w,rfl⟩
    obtain ⟨i,j,eq⟩ := (ints _).mp w.property
    change _≤|((Algebra.norm ℚ (z-w.val):ℚ):ℝ)|; rw [eq]
    simpa only [Rat.cast_div,Rat.cast_abs,Rat.cast_ofNat] using
      (Rat.cast_le (K:=ℝ)).mpr (allErr z ex i j)
private lemma reg (z : K) (ne : ¬excpt z) : m z<6/5 := by
  obtain ⟨a,b,h⟩ := ordinary ne
  exact (dl z ⟨integer a b,(ints _).mpr ⟨a,b,rfl⟩⟩).trans_lt (by
    simpa only [dist,Rat.cast_abs,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr h)

end FourteenNorm

open FourteenNorm in
/-- **The isolated Euclidean minimum of the real quadratic field of radicand 14.**
In the real quadratic field generated by the square root of fourteen, use the absolute value of
the field norm. For a field element z, take the infimum of the errors |N(z−a)| over the whole
integer ring. The first Euclidean minimum is the supremum of these infima: it is 5/4, attained
exactly on the coset of (1+√14)/2. Every other coset has a translate of error strictly below 6/5.
Thus the first minimum is isolated; 5/4 is not the second minimum. This rules out division by
the absolute norm, not a Euclidean algorithm using a different function.

Source: Franz Lemmermeyer, *Euclidean Rings*, [§2, pp. 54–57, (2.2)](https://arxiv.org/pdf/2608.23216#page=56).
The strict bound off the exceptional coset follows here from a rational rectangle cover. -/
public theorem the_isolated_euclidean_minimum_of_the_real_quadratic_field_of_radicand_14 :
    let K := QuadraticAlgebra ℚ (14:ℚ) 0
    let O := integralClosure ℤ K
    let m (z : K) := sInf (Set.range (fun a : O => |((Algebra.norm ℚ (z-a.val):ℚ):ℝ)|))
    let e (z : K) := ∃ a b : ℤ,z.re=a+1/2 ∧ z.im=b+1/2
    (∀ x : K,x ∈ O ↔ ∃ a b : ℤ,x=⟨a,b⟩) ∧
    IsGreatest (Set.range m) (5/4) ∧ sSup (Set.range m)=5/4 ∧
    (∀ z,m z=5/4 ↔ e z) ∧ (∀ z,¬e z → ∃ a : O, |Algebra.norm ℚ (z-a.val)|<6/5) := by
  have H : IsGreatest (Set.range FourteenNorm.m) (5/4) := by
    constructor
    · use ⟨1/2,1/2⟩; exact em _ ⟨0,0,by norm_num,by norm_num⟩
    · rintro _ ⟨z,rfl⟩; by_cases ex : excpt z
      · exact (em z ex).le
      · linarith [reg z ex]
  refine ⟨ints,H,H.csSup_eq,?_,?_⟩
  · intro z; refine ⟨fun h => ?_,em z⟩
    by_contra e; have r := reg z e
    change FourteenNorm.m z=5/4 at h; linarith
  · intro z ne; obtain ⟨a,b,h⟩ := ordinary ne; exact ⟨⟨_,(ints _).mpr ⟨a,b,rfl⟩⟩,h⟩

end MetaMathlibExt
