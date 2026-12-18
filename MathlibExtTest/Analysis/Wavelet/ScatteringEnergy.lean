/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Wavelet.ScatteringEnergy

/-!
# Checks for the windowed scattering energy identity
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Wavelet.Scattering1D
open MathlibExt.Analysis.Wavelet.ScatteringWanted

-- A single coefficient, including the empty path, cannot exceed the input energy.
example {ψ φ f : ℝ → ℂ} (hψ : IsAdmissible ψ φ) (J : ℤ) (hf : MemLp f 2 volume)
    (hr : ∀ x, (f x).im = 0) (p : Σ m, Fin m → {j : ℤ // -J < j}) :
    (∫⁻ x, ‖windowedScattering ψ φ J p.2 f x‖ₑ ^ 2) ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  rw [← tsum_lintegral_windowedScattering_eq hψ J hf hr]
  exact le_tsum (f := fun q : Σ m, Fin m → {j : ℤ // -J < j} ↦
    ∫⁻ x, ‖windowedScattering ψ φ J q.2 f x‖ₑ ^ 2) p

example (ψ φ f : ℝ → ℂ) (J : ℤ) (j : {j : ℤ // -J < j}) :
    windowedScattering ψ φ J (fun _ : Fin 1 ↦ j) f =
      convolution (modulusLayer ψ j f) (lowPass φ J) (ContinuousLinearMap.lsmul ℂ ℂ) volume := rfl
