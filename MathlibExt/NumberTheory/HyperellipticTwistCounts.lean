/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counts on a hyperelliptic curve and its quadratic twist

Over an odd finite field the square-root count is one plus the quadratic character of the
right hand side. A nonsquare twist negates that character, also at zero where the character
vanishes. This gives complementary counts without any restriction on the polynomial's roots.

## References

* K. S. Kedlaya, *The Riemann hypothesis for function fields*, p. 3, quadratic-twist example,
  <https://kskedlaya.org/math204c-spr15/function-field-rh.pdf>.
-/

namespace MathlibExt.NumberTheory

private abbrev Fiber {K : Type*} [Field K] (z : K) := {y : K // y^2=z}
private lemma count_fiber {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (ho : ringChar K ≠ 2) (z : K) :
    (Nat.card (Fiber z) : ℤ) = quadraticChar K z+1 := by
  classical
  let S : Set K := {x | x^2=z}
  have H := quadraticChar_card_sqrts ho z
  change ((S.toFinset.card:ℕ):ℤ) = _ at H
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card] at H
  exact H
private abbrev Points {K : Type*} [Field K] (f : K → K) (t : K) :=
  {a : K × K // t*a.2^2=f a.1}
private def fiberEquiv {K : Type*} [Field K] (f : K → K) {t : K} (ht : t ≠ 0) :
    Points f t ≃ ((x : K) × Fiber (f x/t)) where
  toFun a := ⟨a.val.1,a.val.2,(eq_div_iff ht).mpr ((mul_comm ..).trans a.property)⟩
  invFun a := ⟨(a.1,a.2.val),(mul_comm ..).trans ((eq_div_iff ht).mp a.2.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Complementary point counts for a hyperelliptic quadratic twist.**
Let $K$ be a finite field of odd characteristic and order $q$, let $f$ be a polynomial over
$K$, and let $t$ be a nonsquare in $K$. The affine point counts of $y^2=f(x)$ and
$ty^2=f(x)$ sum to $2q$. Adjoining one point at infinity to each side, as in the smooth
odd-degree model, makes the sum $2q+2$. The affine formula includes fibers with $f(x)=0$.

Source: K. S. Kedlaya, *The Riemann hypothesis for function fields*, p. 3, first display,
<https://kskedlaya.org/math204c-spr15/function-field-rh.pdf>. The notes state the projective
point-count identity; its affine and one-point versions above are derived by counting fibers. -/
public theorem hyperelliptic_twist_point_counts {K : Type*} [Field K] [Fintype K]
    (ho : ringChar K ≠ 2) (f : Polynomial K) (t : K) (ht : ¬IsSquare t) :
    let A := {a : K × K // a.2^2=f.eval a.1}
    let B := {a : K × K // t*a.2^2=f.eval a.1}
    Nat.card A + Nat.card B = 2*Fintype.card K ∧
      Nat.card (Option A) + Nat.card (Option B) = 2*Fintype.card K+2 := by
  classical
  intro A B
  have h0 : t ≠ 0 := fun h ↦ ht (h ▸ IsSquare.zero)
  have e : A ≃ ((x : K) × Fiber (f.eval x)) :=
    { toFun := fun a ↦ ⟨a.val.1,a.val.2,a.property⟩
      invFun := fun a ↦ ⟨(a.1,a.2.val),a.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 (z : K) : Nat.card (Fiber z) + Nat.card (Fiber (z/t)) = 2 := by
    have hh : quadraticChar K (z/t) = -quadraticChar K z := by
      rw [div_eq_mul_inv,map_mul]; have hs : ¬IsSquare t⁻¹ := by simpa using ht
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs]; ring
    have H := count_fiber ho z; have J := count_fiber ho (z/t); omega
  have ha : Nat.card A + Nat.card B = 2*Fintype.card K := by
    rw [Nat.card_congr e,Nat.card_congr (fiberEquiv f.eval h0),Nat.card_sigma,Nat.card_sigma,
      ← Finset.sum_add_distrib]
    simp only [h1,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]
  refine ⟨ha,?_⟩; simp only [Nat.card_eq_fintype_card,Fintype.card_option] at ha ⊢; omega

end MathlibExt.NumberTheory
