/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.LocallyUniformLimit

@[expose] public section

open Filter Topology Metric

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables

/-! A locally uniform limit of holomorphic functions on a ball in `ℂ²` is holomorphic, analytic and
smooth, and the derivatives converge locally uniformly. -/

example {G : ℕ → (Fin 2 → ℂ) → ℂ} {f : (Fin 2 → ℂ) → ℂ}
    (hG : ∀ n, DifferentiableOn ℂ (G n) (ball 0 1))
    (hconv : TendstoLocallyUniformlyOn G f atTop (ball 0 1)) :
    DifferentiableOn ℂ f (ball 0 1) ∧ AnalyticOnNhd ℂ f (ball 0 1) ∧
      ContDiffOn ℂ ⊤ f (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℂ (G n)) (fderiv ℂ f) atTop (ball 0 1) :=
  ⟨differentiableOn_of_tendstoLocallyUniformlyOn hconv (Filter.Eventually.of_forall hG) isOpen_ball,
    analyticOnNhd_of_tendstoLocallyUniformlyOn hconv (Filter.Eventually.of_forall hG) isOpen_ball,
    contDiffOn_of_tendstoLocallyUniformlyOn hconv (Filter.Eventually.of_forall hG) isOpen_ball,
    tendstoLocallyUniformlyOn_fderiv hconv (Filter.Eventually.of_forall hG) isOpen_ball⟩

/-! The same for vector-valued maps on `ℂ³`, converging along a general filter, with the maps only
eventually holomorphic. -/

example {ι : Type*} {φ : Filter ι} [φ.NeBot] {G : ι → (Fin 3 → ℂ) → (Fin 2 → ℂ)}
    {f : (Fin 3 → ℂ) → (Fin 2 → ℂ)} {U : Set (Fin 3 → ℂ)} (hU : IsOpen U)
    (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U) (hconv : TendstoLocallyUniformlyOn G f φ U) :
    DifferentiableOn ℂ f U :=
  differentiableOn_of_tendstoLocallyUniformlyOn hconv hG hU

/-! A sequence of maps holomorphic from some index on. -/

example {G : ℕ → (Fin 2 → ℂ) → ℂ} {f : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)} (hU : IsOpen U)
    (hG : ∀ n ≥ 10, DifferentiableOn ℂ (G n) U) (hconv : TendstoLocallyUniformlyOn G f atTop U) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℂ (G n)) (fderiv ℂ f) atTop U :=
  tendstoLocallyUniformlyOn_fderiv hconv (Filter.eventually_atTop.2 ⟨10, hG⟩) hU

end MathlibExtTest.SeveralComplexVariables
