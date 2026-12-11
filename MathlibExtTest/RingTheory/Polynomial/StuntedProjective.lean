/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.StuntedProjective

/-! # Coordinates in the integral stunted projective polynomial example -/

noncomputable section

namespace Polynomial.StuntedTest

open Stunted
open scoped Polynomial

private def sample : Stunted.gapAlgebra ℤ 3 :=
  ⟨C 2 + C 3 * X ^ 3 - X ^ 4 + C 5 * X ^ 7 + C 11 * X ^ 8, by
    apply (mem_gapAlgebra ℤ).mpr; intro d hd hlt; interval_cases d <;>
      norm_num [coeff_X_pow, coeff_C]⟩

-- For n = 3 the ordered basis is (1, X⁴, X⁵), not (1, X, X²) or (1, X³, X⁴).
-- The degree-three coefficients of the three scalar polynomials come from three different
-- degrees of the original polynomial, including the shifted residues 7 and 8.
example : (((basis ℤ (by decide : 0 < 3)).repr sample 0).val.coeff 3,
      ((basis ℤ (by decide : 0 < 3)).repr sample 1).val.coeff 3,
      ((basis ℤ (by decide : 0 < 3)).repr sample 2).val.coeff 3) = (3, 5, 11) ∧
    ((basis ℤ (by decide : 0 < 3)).repr sample 1).val.coeff 0 = -1 := by
  have h (i : Fin 3) (k : ℕ) := coeff_repr ℤ (by decide : 0 < 3) sample i k
  have a := h 0 1; have b := h 1 1; have c := h 2 1; have e := h 1 0
  norm_num [sample, coeff_X_pow, coeff_C] at a b c e ⊢
  exact ⟨⟨a, b, c⟩, e⟩

-- An actual product of basis elements, over the semiring of natural numbers:
-- X⁴ · X⁴ = X³ · X⁵, where the first factor on the right really is a scalar.
example : (basis ℕ (by decide : 0 < 3) 1) ^ 2 =
    (⟨X ^ 3, ⟨X, expand_X 3⟩⟩ : Scalars ℕ 3) • basis ℕ (by decide : 0 < 3) 2 := by
  apply Subtype.ext
  change (basis ℕ (by decide) (1 : Fin 3)).val ^ 2 =
    X ^ 3 * (basis ℕ (by decide) (2 : Fin 3)).val
  norm_num [basis_val, ← pow_mul, ← pow_add]

-- Adding a term below the first allowed degree is visible even in the truncation.
example : ¬∃ r : ℤ, AdjoinRoot.mk (X ^ 3) (sample.val + X ^ 2) =
    AdjoinRoot.mk (X ^ 3) (C r) := by
  rw [← mem_iff_constant_mod]
  intro h; have hbad := (mem_gapAlgebra ℤ).mp h 2 (by decide) (by decide)
  norm_num [sample, coeff_C, coeff_X_pow] at hbad

-- At n=1, the basis is just 1 and a polynomial is its own unique scalar coefficient.
example (f : Stunted.gapAlgebra ℤ 1) : ((basis ℤ (by decide : 0 < 1)).repr f 0).val = f.val := by
  ext k; simpa using coeff_repr ℤ (by decide : 0 < 1) f 0 k

end Polynomial.StuntedTest
