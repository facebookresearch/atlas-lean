/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EnsembleOptimalControlTendstoEnsembleCostOfTendsto
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for the Γ-convergence of ensemble costs

A concrete one-clone family over `Θ = [0, 1]` whose initial tumour size is the parameter, with
the quadratic penalty `ℓ(N) = N²`. For Dirac parameter measures at `θₖ → θ`, the Γ-convergence
theorem gives the convergence of the optimal values of the single-parameter problems to the
optimal value at `θ`, and every weak limit of their minimisers minimises the cost at `θ`.
-/

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.EnsembleOptimalControl
open WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

namespace DomainsTest.Biology.CancerGenomics.EnsembleOptimalControlTendstoEnsembleCostOfTendsto

/-- The one-clone family on `[0, 1]`: growth rate `1`, carrying capacity `1`, drug sensitivity
`1`, no turnover or switching, and initial tumour size `N₀ = θ`. -/
noncomputable def family (θ : unitInterval) : Params 1 where
  r := fun _ => 1
  K := 1
  dI := fun _ => 1
  dT := fun _ => 0
  A := 0
  AI := 0
  f := fun _ => 1
  N₀ := θ

/-- The family depends continuously on the parameter. -/
theorem family_isContinuousFamily : IsContinuousFamily family :=
  ⟨continuous_const, continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const, continuous_const, continuous_subtype_val⟩

/-- Every member of the family is admissible for `K_min = K_max = 1`. -/
theorem family_isAdmissible (θ : unitInterval) : (family θ).IsAdmissible 1 1 := by
  refine ⟨fun _ => one_pos, fun _ => zero_le_one, fun _ => le_rfl, ⟨fun _ _ _ => ?_, fun _ => ?_⟩,
    ⟨fun _ _ _ => ?_, fun _ => ?_⟩, fun _ => zero_le_one, ?_, ⟨le_rfl, le_rfl⟩, θ.2⟩ <;>
    simp [family]

/-- The Dirac mass at `θ` as a probability measure. -/
noncomputable def diracPM {Θ : Type*} [MeasurableSpace Θ] (θ : Θ) : ProbabilityMeasure Θ :=
  ⟨Measure.dirac θ, inferInstance⟩

/-- Dirac masses at convergent parameters converge weakly-∗. -/
theorem tendsto_diracPM {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] {θs : ℕ → Θ} {θ : Θ} (h : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun k => diracPM (θs k)) atTop (𝓝 (diracPM θ)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  simp only [diracPM, ProbabilityMeasure.coe_mk,
    integral_dirac' _ _ f.continuous.stronglyMeasurable]
  exact (f.continuous.tendsto θ).comp h

/-- **Optimal values at a convergent initial tumour size.** For the one-clone family with
quadratic penalty, horizon `T = 1` and `D_max = 1`, if `θₖ → θ` and each `D⋆ₖ` minimises the
single-parameter cost at `θₖ`, then the optimal values converge to the optimal value at `θ`. -/
theorem tendsto_optimalValue {θs : ℕ → unitInterval} {θ : unitInterval}
    (hθ : Tendsto θs atTop (𝓝 θ)) (Dstar : ℕ → ℝ → ℝ)
    (hDstar : ∀ k, Dstar k ∈ admissibleDoses 1 1)
    (hmin : ∀ k, IsMinOn (ensembleCost (Measure.dirac (θs k)) family 1 1 (fun x => x ^ 2))
      (admissibleDoses 1 1) (Dstar k)) :
    Tendsto (fun k => ensembleCost (Measure.dirac (θs k)) family 1 1 (fun x => x ^ 2) (Dstar k))
      atTop (𝓝 (sInf (ensembleCost (Measure.dirac θ) family 1 1 (fun x => x ^ 2) ''
        admissibleDoses 1 1))) :=
  (tendsto_ensembleCost_of_tendsto family_isContinuousFamily one_pos family_isAdmissible
    one_pos one_pos (contDiff_id.pow 2) (fun x => sq_nonneg x) (diracPM θ)
    (fun k => diracPM (θs k)) (tendsto_diracPM hθ) Dstar hDstar hmin).1

/-- **Weak limits of minimisers are minimisers.** In the setting of `tendsto_optimalValue`,
every weak `L²(0, 1)` limit of a subsequence of the minimisers is an admissible dose that
minimises the cost at the limit parameter `θ`. -/
theorem isMinOn_of_weakL2Tendsto {θs : ℕ → unitInterval} {θ : unitInterval}
    (hθ : Tendsto θs atTop (𝓝 θ)) (Dstar : ℕ → ℝ → ℝ)
    (hDstar : ∀ k, Dstar k ∈ admissibleDoses 1 1)
    (hmin : ∀ k, IsMinOn (ensembleCost (Measure.dirac (θs k)) family 1 1 (fun x => x ^ 2))
      (admissibleDoses 1 1) (Dstar k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {D : ℝ → ℝ}
    (hw : WeakL2Tendsto 1 (fun k => Dstar (φ k)) D) :
    D ∈ admissibleDoses 1 1 ∧
      IsMinOn (ensembleCost (Measure.dirac θ) family 1 1 (fun x => x ^ 2))
        (admissibleDoses 1 1) D :=
  (tendsto_ensembleCost_of_tendsto family_isContinuousFamily one_pos family_isAdmissible
    one_pos one_pos (contDiff_id.pow 2) (fun x => sq_nonneg x) (diracPM θ)
    (fun k => diracPM (θs k)) (tendsto_diracPM hθ) Dstar hDstar hmin).2
    φ D hφ hw

/-- **A constant sequence of parameter measures.** If every `D⋆ₖ` minimises the cost for one
fixed parameter `θ`, the optimal values are the infimum of that cost for every `k`, and the
theorem reduces to the constant sequence converging to its value. -/
theorem tendsto_optimalValue_const (θ : unitInterval) (Dstar : ℕ → ℝ → ℝ)
    (hDstar : ∀ k, Dstar k ∈ admissibleDoses 1 1)
    (hmin : ∀ k, IsMinOn (ensembleCost (Measure.dirac θ) family 1 1 (fun x => x ^ 2))
      (admissibleDoses 1 1) (Dstar k)) :
    Tendsto (fun k => ensembleCost (Measure.dirac θ) family 1 1 (fun x => x ^ 2) (Dstar k))
      atTop (𝓝 (sInf (ensembleCost (Measure.dirac θ) family 1 1 (fun x => x ^ 2) ''
        admissibleDoses 1 1))) :=
  tendsto_optimalValue tendsto_const_nhds Dstar hDstar hmin

end DomainsTest.Biology.CancerGenomics.EnsembleOptimalControlTendstoEnsembleCostOfTendsto
