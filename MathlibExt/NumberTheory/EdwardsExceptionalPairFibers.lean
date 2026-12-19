/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TwistedEdwards
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
private abbrev eqn {K : Type*} [Field K] (c x y : K) := x^2+y^2=1+c*x^2*y^2
private def partners {K : Type*} [Field K] (c x y e : K) :=
  {p : K × K | eqn c p.1 p.2 ∧ c*x*y*p.1*p.2=e}
private def listSet {K : Type*} [Field K] (a b e : K) : Set (K × K) :=
  {(a,e*b),(-a,-(e*b)),(b,e*a),(-b,-(e*a))}
private lemma eliminate {K : Type*} [Field K] (a b u v e : K)
    (ae : a ≠ 0) (be : b ≠ 0)
    (ee : e ^ 2 = 1)
    (prod : u * v = e * a * b) (sum : u ^ 2 + v ^ 2 = a ^ 2 + b ^ 2) : (u,v)∈listSet a b e := by
  have E := congrArg (fun z : K ↦ z^2) prod
  have roots : (u^2-a^2)*(u^2-b^2)=0 := by linear_combination u^2*sum - E - a^2*b^2*ee
  rcases mul_eq_zero.mp roots with s|s <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp s) with rfl|rfl
  · have h : v=e*b := by apply mul_left_cancel₀ ae; linear_combination prod
    exact Or.inl (Prod.ext rfl h)
  · have h : v= -(e*b) := by apply mul_left_cancel₀ ae; linear_combination -prod
    exact Or.inr (Or.inl (Prod.ext rfl h))
  · have h : v=e*a := by apply mul_left_cancel₀ be; linear_combination prod
    exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
  · have h : v= -(e*a) := by apply mul_left_cancel₀ be; linear_combination -prod
    exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h)))
private lemma classify {K : Type*} [Field K] {s x y e : K} (ss : s ≠ 0) (xx : x ≠ 0) (yy : y ≠ 0)
    (h : eqn (s ^ 2) x y) (ee : e ^ 2 = 1) : partners (s ^ 2) x y e=listSet (s*x)⁻¹ (s*y)⁻¹ e := by
  let a := (s*x)⁻¹; let b := (s*y)⁻¹
  have ab : (s^2*x*y)*(a*b)=1 := by dsimp [a,b]; field_simp
  have eq : eqn (s^2) a b := by unfold eqn at h ⊢; dsimp [a,b]; field_simp; linear_combination h
  have nz : s^2*x*y ≠ 0 := by positivity
  ext p; obtain ⟨u,v⟩ := p; change (eqn _ u v ∧ s^2*x*y*u*v=e) ↔ (u,v)∈listSet a b e
  constructor
  · rintro ⟨H,hp⟩; have uv : u * v = e * a * b := by
      apply mul_left_cancel₀ nz; linear_combination hp - e*ab
    have sum : u ^ 2 + v ^ 2 = a ^ 2 + b ^ 2 := by
      unfold eqn at H eq; have E := congrArg (fun k : K ↦ k^2) uv
      linear_combination H-eq+s^2*E+s^2*a^2*b^2*ee
    exact eliminate _ _ _ _ _ (inv_ne_zero (mul_ne_zero ss xx))
      (inv_ne_zero (mul_ne_zero ss yy)) ee uv sum
  · rintro (h|h|h|h) <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> constructor
    all_goals first | (unfold eqn at eq ⊢; linear_combination eq + (b^2-s^2*a^2*b^2)*ee) |
      (unfold eqn at eq ⊢; linear_combination eq + (a^2-s^2*a^2*b^2)*ee) | linear_combination e*ab
private lemma size {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)]
    (a b e : K) (aa : a ≠ 0) (bb : b ≠ 0) (ee : e ^ 2 = 1) :
    (listSet a b e).ncard = if a^2=b^2 then 2 else 4 := by
  classical
  have ne (z : K) (hz : z ≠ 0) : z≠-z := fun h ↦
    hz ((mul_eq_zero.mp (show 2*z=0 by linear_combination h)).resolve_left (NeZero.ne _))
  by_cases same : a^2=b^2
  · simp only [same,ite_true]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with rfl|rfl <;>
      rcases sq_eq_one_iff.mp ee with rfl|rfl <;>
      simp [listSet, Set.ncard_insert_of_notMem, ne, aa, bb, Ne.symm]
  · simp only [same,ite_false]
    obtain ⟨ab,ab'⟩ := not_or.mp (mt sq_eq_sq_iff_eq_or_eq_neg.mpr same)
    have na : -a≠b := fun h ↦ ab' (neg_eq_iff_eq_neg.mp h)
    have nb : -b≠a := Ne.symm ab'
    rcases sq_eq_one_iff.mp ee with rfl|rfl <;>
      simp [listSet, Set.ncard_insert_of_notMem, ne, aa, bb, ab, ab', na, nb, Ne.symm]
private instance edwardsFortyOnePrime : Fact (Nat.Prime 41) := ⟨by decide⟩
private def curve41 := (Finset.univ : Finset (ZMod 41 × ZMod 41)).filter
    (fun p ↦ p.1^2+p.2^2=1-p.1^2*p.2^2)
/-- Ordered affine pairs over the field of 41 elements with $d\,x_1y_1x_2y_2$ equal to the given
value. -/
public def edwardsExceptional41 (e : ZMod 41) := (curve41 ×ˢ curve41).filter
  (fun p ↦ -p.1.1*p.1.2*p.2.1*p.2.2=e)

/-- **The exceptional affine pairs for the two Edwards addition denominators.**
On $x^2+y^2=1+dx^2y^2$, the addition formula has denominators $1\pm d\,x_1x_2y_1y_2$. When $d=s^2$
is a nonzero square and $x_1y_1\ne0$, the partners $(x_2,y_2)$ on the curve making
$d\,x_1y_1x_2y_2=\varepsilon$, for $\varepsilon=\pm1$, are $\pm(1/(sx_1),\varepsilon/(sy_1))$ and
$\pm(1/(sy_1),\varepsilon/(sx_1))$. There are four per sign, or two on a squared-coordinate
diagonal. Axis points have none. For $d=-1$ over the field of 41 elements there are 28 affine points
and 80 ordered exceptional pairs for each sign. These are poles of the addition formula, not
failures of the group operation on the smooth model.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 2, §2.4,
equation (2) and Remark 2.4, pp. 5–6, <https://math.mit.edu/classes/18.783/2019/LectureNotes2.pdf#page=6>.
The nonsquare completeness criterion is known; the split fibers and finite counts are derived. -/
public theorem edwards_addition_exceptional_pair_fibers {K : Type*}
    [Field K] [DecidableEq K] [NeZero (2 : K)]
    (E : TwistedEdwardsCurve K) (ha : E.a = 1) (x y : K) (hxy : E.Equation x y) :
    let S (e : K) := {p : K × K | E.Equation p.1 p.2 ∧ E.d*x*y*p.1*p.2=e}
    Disjoint (S 1) (S (-1)) ∧
    (∀ e : K,e ^ 2 = 1 → (x=0 ∨ y=0 ∨ ¬IsSquare E.d) → S e=∅) ∧
    (∀ s e : K,s^2=E.d → e ^ 2 = 1 → x ≠ 0 → y ≠ 0 →
      let a := (s*x)⁻¹; let b := (s*y)⁻¹
      S e = {(a,e*b),(-a,-(e*b)),(b,e*a),(-b,-(e*a))} ∧
      (S e).ncard=if x^2=y^2 then 2 else 4) ∧
    ((Finset.univ : Finset (ZMod 41 × ZMod 41)).filter
    (fun p ↦ p.1^2+p.2^2=1-p.1^2*p.2^2)).card=28 ∧
    (edwardsExceptional41 1).card = 80 ∧ (edwardsExceptional41 (-1)).card=80 := by
  classical
  have eq (u v : K) : E.Equation u v ↔ eqn E.d u v := by simp [TwistedEdwardsCurve.Equation,eqn,ha]
  have D (e : K) : {p : K × K | E.Equation p.1 p.2 ∧ E.d*x*y*p.1*p.2=e}=partners E.d x y e := by
    ext p; exact and_congr_left' (eq ..)
  dsimp only; refine ⟨Set.disjoint_left.mpr ?_,?_,?_,?_,?_,?_⟩
  · intro p a b; exact (NeZero.ne (2 : K)) (by linear_combination b.2-a.2)
  · intro e sign ax; apply Set.eq_empty_iff_forall_notMem.mpr; rintro p ⟨ok,h⟩
    rcases ax with z|z|ns
    · simp only [z, mul_zero, zero_mul] at h; rw [← h] at sign; norm_num at sign
    · simp only [z, mul_zero, zero_mul] at h; rw [← h] at sign; norm_num at sign
    · have H := E.ne_one_and_ne_neg_one_of_isSquare_of_not_isSquare (ha ▸ IsSquare.one) ns hxy ok
      rcases sq_eq_one_iff.mp sign with rfl|rfl
      · apply H.1; linear_combination h
      · apply H.2; linear_combination h
  · intro s e sq sign nx ny
    have ss : s ≠ 0 := by rintro rfl; exact E.d_ne_zero (by simpa using sq.symm)
    rw [D,← sq]; have H := classify ss nx ny (sq ▸ (eq x y).mp hxy) sign
    rw [H]; refine ⟨rfl,?_⟩
    rw [size _ _ _ (inv_ne_zero (mul_ne_zero ss nx)) (inv_ne_zero (mul_ne_zero ss ny)) sign]
    congr 1; apply propext; rw [inv_pow,inv_pow, inv_inj,mul_pow,mul_pow]
    exact mul_right_inj' (pow_ne_zero 2 ss)
  · exact (by decide +kernel : curve41.card=28)
  · exact (by decide +kernel : (edwardsExceptional41 1).card=80)
  · exact (by decide +kernel : (edwardsExceptional41 (-1)).card=80)

end
end MetaMathlibExt
