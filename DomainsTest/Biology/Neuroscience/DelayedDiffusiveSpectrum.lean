/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DelayedDiffusiveSpectrum

/-!
# Tests for the spectrum of a diffusive neural field with exponential kernels

* Each kernel's `Field` has the common horizon, and `DG(0)` acts site by site as the sum of the
  kernels' variations.
* On real histories, for a continuous firing law with slope `s` at zero, the sum of the kernels'
  nonlinear inputs has derivative the sum of their real variations at the zero history.
* At a shifted decay `kⱼ(z)`, the characteristic polynomial reduces to
  `-2 cⱼ(z) kⱼ(z) Π_{p ≠ j} (kₚ(z)² - kⱼ(z)²)`, the identity behind the set `L`.
* With no kernel, the characteristic polynomial is `α + z - d ρ²` and the boundary matrices are the
  `1 × 1` Neumann conditions `ρ sinh ρ` and `ρ cosh ρ`.
-/

open MeasureTheory Set Domains.Biology.Neuroscience.DelayedDiffusiveKernel
open Domains.Biology.Neuroscience.DelayedDiffusiveSpectrum

namespace DomainsTest.Biology.Neuroscience.DelayedDiffusiveSpectrum

/-- Each kernel's field has the common horizon. -/
example (K : ExpKernelField) (j : Fin K.n) : (K.kernelField j).h = K.h := rfl

/-- `DG(0)` acts at every site as the sum of the kernels' variations. -/
example (K : ExpKernelField) (s : ℝ) (φ : History K.h ℂ) (x : Site) :
    delayedLinearization K s φ x = ∑ j, variation ℂ (K.kernelField j) s φ x := by
  simp [delayedLinearization]

/-- On real histories, the sum of the kernels' nonlinear inputs has derivative the sum of their
real variations at zero. -/
example (K : ExpKernelField) {S : ℝ → ℝ} (hS : Continuous S) {s : ℝ} (hs : HasDerivAt S s 0) :
    HasFDerivAt (fun φ : History K.h ℝ => ∑ j, input (K.kernelField j) S hS φ)
      (∑ j, variation ℝ (K.kernelField j) s : History K.h ℝ →L[ℝ] C(Site, ℝ)) 0 :=
  HasFDerivAt.fun_sum fun j _ => input_hasFDerivAt (K.kernelField j) hS hs

/-- At `ρ = kⱼ(z)`, the characteristic polynomial is `-2 cⱼ kⱼ Π_{p ≠ j} (kₚ² - kⱼ²)`. -/
example (K : ExpKernelField) (s : ℝ) (z : ℂ) (j : Fin K.n) :
    characteristicPolynomial K s z (kernelRate K j z) =
      -2 * kernelCoeff K s j z * kernelRate K j z *
        ∏ p ∈ Finset.univ.erase j, (kernelRate K p z ^ 2 - kernelRate K j z ^ 2) := by
  have h₁ : ∏ p, (kernelRate K p z ^ 2 - kernelRate K j z ^ 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have h₂ : ∑ i, kernelCoeff K s i z * kernelRate K i z *
      ∏ p ∈ Finset.univ.erase i, (kernelRate K p z ^ 2 - kernelRate K j z ^ 2) =
      kernelCoeff K s j z * kernelRate K j z *
        ∏ p ∈ Finset.univ.erase j, (kernelRate K p z ^ 2 - kernelRate K j z ^ 2) := by
    refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j) h)
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hij h.symm, Finset.mem_univ j⟩)
      (sub_self _), mul_zero]
  rw [characteristicPolynomial, h₁, h₂]
  ring

/-- A field with no exponential kernel. -/
noncomputable abbrev noKernel : ExpKernelField where
  n := 0
  h := 2
  offset := 0
  α := 1
  d := 1
  μ := Fin.elim0
  η := Fin.elim0
  offset_nonneg := le_rfl
  horizon := by norm_num
  decay_pos := fun j => j.elim0
  leak_pos := one_pos
  diffusion_pos := one_pos
  amplitude_ne := fun j => j.elim0

/-- With no kernel, the characteristic polynomial is `α + z - d ρ²`. -/
example (s : ℝ) (z ρ : ℂ) : characteristicPolynomial noKernel s z ρ = 1 + z - ρ ^ 2 := by
  simp [characteristicPolynomial, noKernel]

/-- With no kernel, the even boundary matrix is the `1 × 1` Neumann condition `ρ sinh ρ`. -/
example (z : ℂ) (ρ : Fin 1 → ℂ) :
    (evenBoundaryMatrix noKernel z ρ).det = ρ 0 * Complex.sinh (ρ 0) := by
  change Matrix.det (n := Fin 1) (evenBoundaryMatrix noKernel z ρ) = _
  rw [Matrix.det_fin_one]
  exact Fin.lastCases_last (n := 0) (motive := fun _ => ℂ) (last := ρ 0 * Complex.sinh (ρ 0))
    (cast := fun j => j.elim0)

/-- With no kernel, the odd boundary matrix is the `1 × 1` Neumann condition `ρ cosh ρ`. -/
example (z : ℂ) (ρ : Fin 1 → ℂ) :
    (oddBoundaryMatrix noKernel z ρ).det = ρ 0 * Complex.cosh (ρ 0) := by
  change Matrix.det (n := Fin 1) (oddBoundaryMatrix noKernel z ρ) = _
  rw [Matrix.det_fin_one]
  exact Fin.lastCases_last (n := 0) (motive := fun _ => ℂ) (last := ρ 0 * Complex.cosh (ρ 0))
    (cast := fun j => j.elim0)

end DomainsTest.Biology.Neuroscience.DelayedDiffusiveSpectrum
