/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonCountableCut

/-! # A version of a Poisson process with measurable evaluations -/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace ProbabilityTheory.IsPoissonProcess

private lemma aemeasurable_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (t : ℝ≥0) :
    AEMeasurable (N t) P := by
  refine (hN.hasLaw_sub (s := 0) (t := t) zero_le).aemeasurable.congr ?_
  filter_upwards [hN.ae_zero] with ω hw using by simp [hw]

/-- **Measurable count coordinates without changing a right-continuous Poisson path.** A
Poisson process with almost surely right-continuous paths has a version with measurable
evaluations. The two versions agree at every time on one common full-measure event.

Source: derived here by taking measurable versions at the countably many dyadic times, then
recovering every other count by the eventual value along dyadic approximations from above. -/
theorem exists_measurable_count_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ N t ω)) :
    ∃ M : ℝ≥0 → Ω → ℕ, (∀ t, Measurable (M t)) ∧ ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  let V (n j : ℕ) := (aemeasurable_count hN (gridTime n j)).mk (N (gridTime n j))
  let M (t : ℝ≥0) (ω : Ω) := stableNat (fun n ↦ V n (upperIndex n t)) ω
  have hm (n j : ℕ) : Measurable (V n j) := (aemeasurable_count hN _).measurable_mk
  refine ⟨M, fun t ↦ measurable_stableNat (fun n ↦ hm n (upperIndex n t)), ?_⟩
  have hv : ∀ᵐ ω ∂P, ∀ n j, V n j ω = N (gridTime n j) ω := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ ?_
    exact (aemeasurable_count hN _).ae_eq_mk.symm
  filter_upwards [hc, hv] with ω hω hve
  intro t
  have ht := tendsto_gridTime_upperIndex t
  have hle : ∀ᶠ n in atTop, gridTime n (upperIndex n t) ∈ Ici t :=
    Eventually.of_forall fun n ↦ (upperIndex_le_iff n _ _).mp le_rfl
  have hright : Tendsto (fun u ↦ N u ω) (𝓝[Ici t] t) (𝓝 (N t ω)) :=
    (isRightContinuous_iff_continuousWithinAt_Ici.mp hω) t
  have he := (hright.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hle⟩)).eventually
    (mem_nhds_discrete.mpr (mem_singleton _))
  apply stableNat_eq
  exact he.mono (fun n hn ↦ (hve n (upperIndex n t)).trans hn)

/-- **Poisson process laws are invariant under indistinguishability.** Let $N$ be a Poisson
process of rate $r$ on a measure space. If the count path $M$ satisfies $M(t)=N(t)$ at all
$t\geq 0$ on one common full-measure event, then $M$ is a Poisson process of rate $r$ for the
same measure.

Source: derived here by almost-sure congruence of all increment laws and independence. -/
theorem of_ae_path_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N M : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P)
    (h : ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω) : IsPoissonProcess M r P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [h, hN.ae_zero] with ω he h0
    exact (he 0).trans h0
  · filter_upwards [h, hN.ae_monotone] with ω he hmo
    intro s t hst
    simpa only [he s, he t] using hmo hst
  · intro n t ht
    refine iIndepFun.congr (fun i ↦ ?_) (hN.hasIndepIncrements n t ht)
    filter_upwards [h] with ω hω
    rw [hω, hω]
  · intro s t hst
    refine (hN.hasLaw_sub hst).congr ?_
    filter_upwards [h] with ω hω
    rw [hω, hω]

end ProbabilityTheory.IsPoissonProcess

namespace ProbabilityTheory

/-- **Measurable versions of countably many independent drivers.** Countably many independent
Poisson count paths with almost surely right-continuous trajectories can be replaced by paths with
measurable evaluations. The replacements preserve all process laws, independence of the paths,
and pointwise equality of the entire array on one full-measure event.

Source: derived here by taking a countable intersection of the single-path version events. -/
theorem exists_measurable_poisson_family_version {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {N : ι → ℝ≥0 → Ω → ℕ} {r : ι → ℝ≥0}
    (hN : ∀ i, IsPoissonProcess (N i) (r i) P)
    (hR : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ N i t ω))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P) :
    ∃ M : ι → ℝ≥0 → Ω → ℕ, (∀ i t, Measurable (M i t)) ∧
      (∀ i, IsPoissonProcess (M i) (r i) P) ∧
      iIndepFun (fun i ω t ↦ M i t ω) P ∧
      ∀ᵐ ω ∂P, ∀ i t, M i t ω = N i t ω := by
  choose M hm he using fun i ↦ (hN i).exists_measurable_count_version (hR i)
  refine ⟨M, hm, fun i ↦ (hN i).of_ae_path_eq (he i), ?_, ae_all_iff.mpr he⟩
  refine iIndepFun.congr (fun i ↦ ?_) hi
  filter_upwards [he i] with ω hω
  exact funext fun t ↦ (hω t).symm

end ProbabilityTheory
