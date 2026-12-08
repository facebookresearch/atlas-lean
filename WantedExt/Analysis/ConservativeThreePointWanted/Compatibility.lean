/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.ConservativeThreePointWanted

open MathlibExt.Analysis.FiniteVolume

-- Keep all conclusions and named assumptions available through the original import path.
set_option linter.unusedVariables false in
example
    (f : ℝ → ℝ) (hf : Continuous f)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hconsistent : ∀ u : ℝ, F (u, u) = f u)
    (Δx Δt : ℝ) (hΔx : 0 < Δx) (hΔt : 0 < Δt) :
    (∀ (hlocal : LocallyLipschitz F) (hzero : f 0 = 0)
        (U : ℕ → ℤ → ℝ) (n : ℕ) (hU : Summable (U n))
        (hupdate : ∀ j : ℤ,
          U (n + 1) j = threePointUpdate F (Δt / Δx) (U n) j),
      Summable (fun j : ℤ => F (U n j, U n (j + 1))) ∧
      (∑' j : ℤ, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 ∧
      Summable (U (n + 1)) ∧
      (∑' j : ℤ, U (n + 1) j * Δx) = ∑' j : ℤ, U n j * Δx) ∧
    (∀ (N : ℕ) [NeZero N] (U : ℕ → ZMod N → ℝ) (n : ℕ)
        (hupdate : ∀ j : ZMod N,
          U (n + 1) j = threePointUpdate F (Δt / Δx) (U n) j),
      (∑ j : ZMod N, (F (U n j, U n (j + 1)) - F (U n (j - 1), U n j))) = 0 ∧
      (∑ j : ZMod N, U (n + 1) j * Δx) = ∑ j : ZMod N, U n j * Δx) :=
  threePoint_mass_eq f hf F hF hconsistent Δx Δt hΔx hΔt
