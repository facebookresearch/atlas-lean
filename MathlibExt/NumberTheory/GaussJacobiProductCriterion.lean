/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The exception to the Gauss–Jacobi product identity

## References

* K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, §2.
-/

namespace FiniteField

/-- **Exact scope of the Gauss–Jacobi product identity.** For a nontrivial complex additive
character $e$ of a finite field and complex multiplicative characters $\chi,\phi$ extended by
zero at zero, $G(\chi,e)G(\phi,e)=J(\chi,\phi)G(\chi\phi,e)$ holds if and only if
$\chi\phi$ is nontrivial.

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf), §2, Theorems 2.4 and 2.8, pp. 3–4. -/
public theorem gaussSum_product_eq_iff {F : Type*} [Field F] [Fintype F]
    (χ φ : MulChar F ℂ) {e : AddChar F ℂ} (he : e ≠ 1) :
    gaussSum χ e * gaussSum φ e = jacobiSum χ φ * gaussSum (χ * φ) e ↔ χ * φ ≠ 1 := by
  refine ⟨fun H h => ?_, fun h => ?_⟩
  swap
  · simpa only [mul_comm] using (jacobiSum_mul_nontrivial h e).symm
  have hq : (Fintype.card F : ℂ) ≠ 1 := by exact_mod_cast (Fintype.one_lt_card (α := F)).ne'
  rw [h, gaussSum_one_left he] at H
  obtain rfl := eq_inv_of_mul_eq_one_right h
  by_cases hc : χ = 1
  · subst χ; simp only [inv_one, gaussSum_one_left he, jacobiSum_one_one] at H
    apply hq; linear_combination H
  · have H' := gaussSum_mul_gaussSum_eq_card hc (AddChar.IsPrimitive.of_ne_one he)
    rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹ e, mul_left_comm, H', MulChar.inv_apply', inv_neg_one,
      jacobiSum_nontrivial_inv hc, neg_mul_neg, mul_one] at H
    exact hq (mul_left_cancel₀ (show χ (-1) ≠ 0 from (isUnit_neg_one.map χ).ne_zero) (by
      simpa only [mul_one] using H : χ (-1) * (Fintype.card F : ℂ) = χ (-1) * 1))

end FiniteField
