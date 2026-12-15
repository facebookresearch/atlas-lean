/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Convergence in distribution from distribution functions

On `ι → ℝ` for a finite type `ι`, convergence of the joint distribution functions at every point
gives convergence in distribution; and on `ℝ`, convergence in distribution gives convergence of
the distribution functions at every point that is not an atom of the limit.
-/

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageWanted

open MeasureTheory ProbabilityTheory Filter Topology

-- A half-open box is a lower orthant minus finitely many lower orthants.
private lemma pi_Ioc_eq_Iic_sdiff {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) :
    Set.univ.pi (fun j => Set.Ioc (a j) (b j)) =
      Set.Iic b \ ⋃ j, Set.Iic (Function.update b j (min (a j) (b j))) := by
  ext x
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic,
    Set.mem_iUnion, not_exists, Pi.le_def]
  constructor
  · intro h
    refine ⟨fun j => (h j).2, fun j hj => ?_⟩
    have := hj j
    simp only [Function.update_self] at this
    exact (h j).1.not_ge (this.trans (min_le_left _ _))
  · rintro ⟨hb, hn⟩ j
    refine ⟨?_, hb j⟩
    by_contra hc
    push Not at hc
    apply hn j
    intro k
    by_cases hk : k = j
    · subst hk
      simpa using le_min hc (hb k)
    · simpa [Function.update_of_ne hk] using hb k

theorem tendstoInDistribution_of_tendsto_cdf_pi {ι : Type*} [Finite ι] {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q] (X : ℕ → Ω → ι → ℝ) (Z : Ω' → ι → ℝ)
    (hX : ∀ N, Measurable (X N)) (hZ : Measurable Z)
    (hcdf : ∀ y : ι → ℝ, Tendsto (fun N => (P {ω | ∀ j, X N ω j ≤ y j}).toReal) atTop
      (𝓝 (Q {ω | ∀ j, Z ω j ≤ y j}).toReal)) :
    TendstoInDistribution X atTop Z (fun _ => P) Q := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun N => (hX N).aemeasurable, hZ.aemeasurable, ?_⟩
  have hmeas : ∀ s ∈ Set.range (Set.Iic : (ι → ℝ) → Set (ι → ℝ)), MeasurableSet s := by
    rintro _ ⟨y, rfl⟩
    exact measurableSet_Iic
  -- Convergence on lower orthants is the hypothesis.
  have hIic : ∀ s ∈ Set.range (Set.Iic : (ι → ℝ) → Set (ι → ℝ)),
      Tendsto (fun N => (P.map (X N)).real s) atTop (𝓝 ((Q.map Z).real s)) := by
    rintro _ ⟨y, rfl⟩
    simp only [Measure.real, Measure.map_apply (hX _) measurableSet_Iic,
      Measure.map_apply hZ measurableSet_Iic]
    exact hcdf y
  -- Convergence on half-open boxes, by inclusion-exclusion over lower orthants.
  have hbox : ∀ a b : ι → ℝ, Tendsto (fun N => (P.map (X N)).real
      (Set.univ.pi fun j => Set.Ioc (a j) (b j))) atTop
      (𝓝 ((Q.map Z).real (Set.univ.pi fun j => Set.Ioc (a j) (b j)))) := by
    intro a b
    let t : Finset (Set (ι → ℝ)) :=
      Finset.univ.image fun j => Set.Iic (Function.update b j (min (a j) (b j)))
    have ht : ∀ s ∈ t, s ∈ Set.range (Set.Iic : (ι → ℝ) → Set (ι → ℝ)) := by
      simp [t]
    have hpi : IsPiSystem (Set.range (Set.Iic : (ι → ℝ) → Set (ι → ℝ))) := by
      rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ -
      exact ⟨y ⊓ z, Set.Iic_inter_Iic.symm⟩
    have hunion := hpi.tendsto_measureReal_biUnion
      (μ := fun N => P.map (X N)) (ν := Q.map Z) ht hmeas hIic
      (fun s _ => measure_ne_top _ s) (fun s _ N => measure_ne_top _ s)
    have heq : Set.univ.pi (fun j => Set.Ioc (a j) (b j)) = Set.Iic b \ ⋃ s ∈ t, s := by
      rw [pi_Ioc_eq_Iic_sdiff]
      simp [t]
    have hsub : (⋃ s ∈ t, s) ⊆ Set.Iic b := by
      refine Set.iUnion₂_subset fun s hs => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
      refine Set.Iic_subset_Iic.2 fun k => ?_
      by_cases hk : k = j
      · subst hk
        simp
      · simp [Function.update_of_ne hk]
    have hm : MeasurableSet (⋃ s ∈ t, s) :=
      Finset.measurableSet_biUnion t fun s hs => hmeas s (ht s hs)
    have hdiff (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] :
        μ.real (Set.Iic b \ ⋃ s ∈ t, s) = μ.real (Set.Iic b) - μ.real (⋃ s ∈ t, s) :=
      measureReal_sdiff hsub hm
    simp only [heq, hdiff]
    exact (hIic _ ⟨b, rfl⟩).sub hunion
  let μ : ℕ → ProbabilityMeasure (ι → ℝ) := fun N => ⟨P.map (X N), inferInstance⟩
  let ν : ProbabilityMeasure (ι → ℝ) := ⟨Q.map Z, inferInstance⟩
  change Tendsto μ atTop (𝓝 ν)
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
    (S := {s | ∃ a b : ι → ℝ, s = Set.univ.pi fun j => Set.Ioc (a j) (b j)}) ?_ ?_ ?_ ?_
  · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _
    refine ⟨a ⊔ c, b ⊓ d, ?_⟩
    rw [← Set.pi_inter_distrib]
    simp only [Set.Ioc_inter_Ioc]
    rfl
  · rintro _ ⟨a, b, rfl⟩
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨Set.univ.pi fun j => Set.Ioc (x j - δ / 2) (x j + δ / 2), ⟨_, _, rfl⟩, ?_, ?_⟩
    · exact set_pi_mem_nhds Set.finite_univ fun j _ => Ioc_mem_nhds (by linarith) (by linarith)
    · intro y hy
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro j
      have := hy j (Set.mem_univ j)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [this.1, this.2]
  · rintro _ ⟨a, b, rfl⟩
    rw [← NNReal.tendsto_coe]
    simp only [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact hbox a b

theorem tendsto_cdf_of_tendstoInDistribution {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω')
    [IsProbabilityMeasure Q] (X : ℕ → Ω → ℝ) (Z : Ω' → ℝ)
    (h : TendstoInDistribution X atTop Z (fun _ => P) Q) (y : ℝ) (hy : Q {ω | Z ω = y} = 0) :
    Tendsto (fun N => (P {ω | X N ω ≤ y}).toReal) atTop (𝓝 (Q {ω | Z ω ≤ y}).toReal) := by
  have hZ := h.aemeasurable_limit
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Set.Iic y) (by
      change (Q.map Z) (frontier (Set.Iic y)) = 0
      rw [frontier_Iic, Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton y)]
      exact hy)
  simp only [ProbabilityMeasure.coe_mk] at key
  rw [Measure.map_apply_of_aemeasurable hZ measurableSet_Iic] at key
  have hX : ∀ N, P.map (X N) (Set.Iic y) = P {ω | X N ω ≤ y} := fun N =>
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable N) measurableSet_Iic
  simp_rw [hX] at key
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key

end WantedExt.Biology.SlowestFirstPassageWanted
