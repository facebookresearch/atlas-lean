/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.EnsembleOptimalControlAeMinimumOfIsMinOnEnsembleCost
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for the bang-bang structure of optimal doses

Corollaries of
`WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted.ae_minimum_of_isMinOn_ensembleCost`
that exercise each case it distinguishes: off the zero set of the switching function an optimal
dose is bang-bang (`0` or `D_max`); a positive switching function forces the dose `0` and a
negative one forces `D_max`; and for a single parameter vector (the Dirac measure on `Unit`) the
statement becomes the minimum principle for one trajectory cost and one adjoint.
-/

open MeasureTheory Set Filter
open Domains.Biology.CancerGenomics.EnsembleOptimalControl
open WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

namespace DomainsTest.Biology.CancerGenomics.EnsembleOptimalControlAeMinimumOfIsMinOnEnsembleCost

variable {n : ℕ} {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
  [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Off the zero set of the switching function, an optimal dose takes only the values `0` and
`D_max`. -/
theorem ae_bangBang {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ}
    (hKmin : 0 < Kmin) (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax)
    (hT : 0 < T) {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (μ : ProbabilityMeasure Θ) {Dstar : ℝ → ℝ} (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (hmin : IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) Dstar)
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ Dstar (trajectory Dmax (P θ) T Dstar) (g θ)) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      switchingFunction (μ : Measure Θ) P Dmax T Dstar g t ≠ 0 → Dstar t = 0 ∨ Dstar t = Dmax := by
  filter_upwards [ae_minimum_of_isMinOn_ensembleCost hP hKmin hadm hDmax hT hℓ hℓ0 μ hDstar hmin
    hg] with t ht hψ
  obtain ⟨-, hpos, hneg⟩ := ht
  rcases lt_or_gt_of_ne hψ with h | h
  · exact Or.inr (hneg h)
  · exact Or.inl (hpos h)

/-- Where the switching function is positive almost everywhere, the optimal dose is `0` almost
everywhere: no treatment is optimal. -/
theorem ae_eq_zero_of_pos {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ}
    (hKmin : 0 < Kmin) (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax)
    (hT : 0 < T) {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (μ : ProbabilityMeasure Θ) {Dstar : ℝ → ℝ} (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (hmin : IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) Dstar)
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ Dstar (trajectory Dmax (P θ) T Dstar) (g θ))
    (hψ : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      0 < switchingFunction (μ : Measure Θ) P Dmax T Dstar g t) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Dstar t = 0 := by
  filter_upwards [ae_minimum_of_isMinOn_ensembleCost hP hKmin hadm hDmax hT hℓ hℓ0 μ hDstar hmin
    hg, hψ] with t ht h
  exact ht.2.1 h

/-- Where the switching function is negative almost everywhere, the optimal dose is the maximal
dose almost everywhere. -/
theorem ae_eq_max_of_neg {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ}
    (hKmin : 0 < Kmin) (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax)
    (hT : 0 < T) {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (μ : ProbabilityMeasure Θ) {Dstar : ℝ → ℝ} (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (hmin : IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) Dstar)
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ Dstar (trajectory Dmax (P θ) T Dstar) (g θ))
    (hψ : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      switchingFunction (μ : Measure Θ) P Dmax T Dstar g t < 0) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Dstar t = Dmax := by
  filter_upwards [ae_minimum_of_isMinOn_ensembleCost hP hKmin hadm hDmax hT hℓ hℓ0 μ hDstar hmin
    hg, hψ] with t ht h
  exact ht.2.2 h

/-- **Single-parameter minimum principle.** For one admissible parameter vector `p` (the Dirac
measure on `Unit`), a dose minimising the trajectory cost `∫₀ᵀ ℓ(N_D(t)) dt` over the admissible
doses minimises `ψ(t) v` over `v ∈ [0, D_max]` for almost every `t`, where
`ψ(t) = g(t) · F₁(X_{D⋆}(t))` for the adjoint `g` along the optimal trajectory. -/
theorem single_ae_minimum {p : Params n} {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hp : p.IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T) {ℓ : ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) {Dstar : ℝ → ℝ}
    (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (hmin : IsMinOn (fun D => ∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax p T D t)))
      (admissibleDoses T Dmax) Dstar)
    {g : ℝ → Fin n → ℝ} (hg : IsAdjoint Dmax p T ℓ Dstar (trajectory Dmax p T Dstar) g) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ v ∈ Icc 0 Dmax,
      (∑ i, g t i * controlField Dmax p (trajectory Dmax p T Dstar t) i) * Dstar t ≤
        (∑ i, g t i * controlField Dmax p (trajectory Dmax p T Dstar t) i) * v := by
  let μ : ProbabilityMeasure Unit := ⟨Measure.dirac (), inferInstance⟩
  have hμ : (μ : Measure Unit) = Measure.dirac () := rfl
  have hcost : ∀ D, ensembleCost (μ : Measure Unit) (fun _ => p) Dmax T ℓ D =
      ∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax p T D t)) := fun D => by
    rw [ensembleCost, hμ, integral_dirac]
  have hψ : ∀ t, switchingFunction (μ : Measure Unit) (fun _ => p) Dmax T Dstar (fun _ => g) t =
      ∑ i, g t i * controlField Dmax p (trajectory Dmax p T Dstar t) i := fun t => by
    rw [switchingFunction, hμ, integral_dirac]
  have hP : IsContinuousFamily (fun _ : Unit => p) :=
    ⟨continuous_const, continuous_const, continuous_const, continuous_const, continuous_const,
      continuous_const, continuous_const, continuous_const⟩
  have hmin' : IsMinOn (ensembleCost (μ : Measure Unit) (fun _ => p) Dmax T ℓ)
      (admissibleDoses T Dmax) Dstar := by
    simpa only [IsMinOn, IsMinFilter, hcost] using hmin
  filter_upwards [ae_minimum_of_isMinOn_ensembleCost hP hKmin (fun _ => hp) hDmax hT hℓ hℓ0 μ
    hDstar hmin' (g := fun _ => g) fun _ => hg] with t ht
  simpa only [hψ] using ht.1

end DomainsTest.Biology.CancerGenomics.EnsembleOptimalControlAeMinimumOfIsMinOnEnsembleCost
