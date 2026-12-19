/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinaryIsotropyPrimeDensity

#print axioms MathlibExt.NumberTheory.binary_isotropy_prime_density

open Filter Topology in
/-- The anisotropic diagonal form `x² + y²`: the primes where it is isotropic have density 1/2. -/
example :
    let S := {p : Nat.Primes | letI : Fact p.val.Prime := ⟨p.prop⟩
                               ∃ x y : ℚ_[p], (x≠0 ∨ y≠0) ∧ ((1:ℚ):ℚ_[p])*x^2+((1:ℚ):ℚ_[p])*y^2=0}
    Tendsto (fun s : ℝ ↦ (∑' p : S, ((p.val.val:ℕ):ℝ)^(-s))/(∑' p : Nat.Primes,(p.val:ℝ)^(-s)))
      (𝓝[>] 1) (𝓝 (1/2)) := by
  refine MathlibExt.NumberTheory.binary_isotropy_prime_density 1 1 ?_
  rintro ⟨x, y, hne, h⟩
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  rcases hne with hne | hne <;> contradiction

/-- The isotropic form `x² − y²` is excluded: it fails the anisotropy hypothesis. -/
example : ∃ x y : ℚ, (x≠0 ∨ y≠0) ∧ 1*x^2+(-1)*y^2=0 := ⟨1, 1, Or.inl one_ne_zero, by norm_num⟩
