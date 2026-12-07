/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.AddCircle.WienerOneOverF
import Mathlib.Analysis.Analytic.Constructions

open MathlibExt.Analysis.WienerLevyWanted.Analysis.WienerLevy

variable {T : ℝ} [Fact (0 < T)]

private theorem first_mode_mem : InWienerAlgebra (fourier (T := T) 1) := by
  show Summable (fourierCoeff (fourier (T := T) 1))
  rw [fourierCoeff_fourier]
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  exact Pi.single_eq_of_ne (M := fun _ : ℤ => ℂ)
    (fun h => hn (Finset.mem_singleton.mpr h)) 1

-- The polynomial case sends the first mode to its pointwise square.
example : ∃ g : C(AddCircle T, ℂ),
    (∀ x, g x = (fourier (T := T) 1 x) ^ 2) ∧ InWienerAlgebra g := by
  exact wiener_levy_analytic_calculus (fourier (T := T) 1) (fun z => z ^ 2) Set.univ
    first_mode_mem isOpen_univ (Set.subset_univ _) (fun _ _ => by fun_prop)

-- The reciprocal need only be analytic away from zero, not on the whole plane.
example : ∃ g : C(AddCircle T, ℂ),
    (∀ x, g x = (fourier (T := T) 1 x)⁻¹) ∧ InWienerAlgebra g := by
  let U : Set ℂ := ({0} : Set ℂ)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hr : Set.range (fourier (T := T) 1) ⊆ U := by
    rintro _ ⟨x, rfl⟩
    change fourier (T := T) 1 x ≠ 0
    rw [fourier_apply]
    exact Circle.coe_ne_zero _
  have hφ : AnalyticOnNhd ℂ (fun z : ℂ => z⁻¹) U := by
    intro z hz
    exact analyticAt_id.fun_inv (by simpa [U] using hz)
  exact wiener_levy_analytic_calculus (fourier (T := T) 1) (fun z => z⁻¹) U first_mode_mem
    hU hr hφ
