/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.MinkowskiPrimeGenerators

open NumberField NumberField.InfinitePlace Ideal Module
open scoped nonZeroDivisors Real

-- To prove that a subgroup is the whole class group, it suffices to include these classes.
example (K : Type*) [Field K] [NumberField K] (H : Subgroup (ClassGroup (𝓞 K)))
    (h : ∀ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime →
      (absNorm (P : Ideal (𝓞 K)) : ℝ) ≤ (4 / Real.pi) ^ nrComplexPlaces K *
        ((Nat.factorial (finrank ℚ K) : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) * Real.sqrt |discr K|) →
      ClassGroup.mk0 P ∈ H) : H = ⊤ := by
  apply eq_top_iff.mpr
  rw [← closure_mk0_prime_norm_le_minkowski K, Subgroup.closure_le]
  rintro _ ⟨P, ⟨hp, hb⟩, rfl⟩
  exact h P hp hb

#print axioms NumberField.closure_mk0_liesOver_prime_le_minkowski
