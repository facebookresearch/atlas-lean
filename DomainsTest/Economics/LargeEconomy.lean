/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.LargeEconomy
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
/-! Tests for large economies with agent and characteristic spaces. -/

namespace Domains.Economics.LargeEconomy.Tests

open MeasureTheory MathlibExt.Economics Set
open scoped BoundedContinuousFunction

variable {ℓ : ℕ}

private lemma mem_graph (R : MonotonicPreference ℓ) (x y : Fin ℓ → ℝ) :
    (x, y) ∈ R.graph ↔ ∃ (hx : 0 ≤ x) (hy : 0 ≤ y), R.toPreference.R ⟨y, hy⟩ ⟨x, hx⟩ := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a.2, b.2, hab⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), h, rfl⟩

-- Each graph is a monotonic preference relation on `ℝ^ℓ_+` in Hildenbrand's sense: a nonempty
-- closed subset of `ℝ^ℓ × ℝ^ℓ`, reflexive and complete on its consumption set `ℝ^ℓ_+`,
-- transitive and monotonic.
example (R : MonotonicPreference ℓ) :
    R.graph.Nonempty ∧ IsClosed R.graph ∧
      (∀ x y, (x, y) ∈ R.graph → (x, x) ∈ R.graph ∧ (y, y) ∈ R.graph) ∧
      (∀ x y, (x, x) ∈ R.graph → (y, y) ∈ R.graph → (x, y) ∈ R.graph ∨ (y, x) ∈ R.graph) ∧
      (∀ x y z, (x, y) ∈ R.graph → (y, z) ∈ R.graph → (x, z) ∈ R.graph) ∧
      (∀ x, (x, x) ∈ R.graph ↔ 0 ≤ x) ∧
      ∀ x y, 0 ≤ x → x ≤ y → x ≠ y → (x, y) ∈ R.graph ∧ (y, x) ∉ R.graph := by
  have hrefl : ∀ a : Commodity ℓ, R.toPreference.R a a := fun a =>
    (R.toPreference.complete a a).elim id id
  refine ⟨⟨(0, 0), (mem_graph R 0 0).2 ⟨le_rfl, le_rfl, hrefl _⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : Topology.IsClosedEmbedding (Prod.map (Subtype.val : Commodity ℓ → Fin ℓ → ℝ)
        (Subtype.val : Commodity ℓ → Fin ℓ → ℝ)) :=
      isClosed_Ici.isClosedEmbedding_subtypeVal.prodMap isClosed_Ici.isClosedEmbedding_subtypeVal
    exact he.isClosedMap _ R.isClosed_graph
  · intro x y h
    obtain ⟨hx, hy, -⟩ := (mem_graph R x y).1 h
    exact ⟨(mem_graph R x x).2 ⟨hx, hx, hrefl _⟩, (mem_graph R y y).2 ⟨hy, hy, hrefl _⟩⟩
  · intro x y hx hy
    obtain ⟨hx, -, -⟩ := (mem_graph R x x).1 hx
    obtain ⟨hy, -, -⟩ := (mem_graph R y y).1 hy
    rcases R.toPreference.complete ⟨y, hy⟩ ⟨x, hx⟩ with h | h
    · exact Or.inl ((mem_graph R x y).2 ⟨hx, hy, h⟩)
    · exact Or.inr ((mem_graph R y x).2 ⟨hy, hx, h⟩)
  · intro x y z hxy hyz
    obtain ⟨hx, hy, h1⟩ := (mem_graph R x y).1 hxy
    obtain ⟨_, hz, h2⟩ := (mem_graph R y z).1 hyz
    exact (mem_graph R x z).2 ⟨hx, hz, R.toPreference.trans h2 h1⟩
  · intro x
    exact ⟨fun h => ((mem_graph R x x).1 h).1, fun hx => (mem_graph R x x).2 ⟨hx, hx, hrefl _⟩⟩
  · intro x y hx hxy hne
    have hy : 0 ≤ y := hx.trans hxy
    have hs := R.strictPref_of_lt ⟨x, hx⟩ ⟨y, hy⟩ hxy (fun h => hne (congrArg Subtype.val h))
    refine ⟨(mem_graph R x y).2 ⟨hx, hy, hs.1⟩, fun h => hs.2 ?_⟩
    obtain ⟨_, _, h⟩ := (mem_graph R y x).1 h
    exact h

-- Conversely, each such set is a graph: the set of its relation on `ℝ^ℓ_+`.
example (S : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ))) (hS : IsClosed S)
    (hrefl : ∀ x y, (x, y) ∈ S → (x, x) ∈ S ∧ (y, y) ∈ S)
    (hcomp : ∀ x y, (x, x) ∈ S → (y, y) ∈ S → (x, y) ∈ S ∨ (y, x) ∈ S)
    (htrans : ∀ x y z, (x, y) ∈ S → (y, z) ∈ S → (x, z) ∈ S)
    (hcons : ∀ x, (x, x) ∈ S ↔ 0 ≤ x)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → x ≠ y → (x, y) ∈ S ∧ (y, x) ∉ S) :
    ∃ R : MonotonicPreference ℓ, R.graph = S := by
  let R : MonotonicPreference ℓ :=
    { toPreference :=
        { R := fun a b => ((b : Fin ℓ → ℝ), (a : Fin ℓ → ℝ)) ∈ S
          complete := fun a b =>
            (hcomp b a ((hcons b).2 b.2) ((hcons a).2 a.2)).elim Or.inl Or.inr
          trans := fun h1 h2 => htrans _ _ _ h2 h1 }
      isClosed_graph := hS.preimage (by fun_prop)
      strictPref_of_lt := fun a b hab hne =>
        hmono a b a.2 hab (fun h => hne (Subtype.ext h)) }
  refine ⟨R, Set.ext fun ⟨x, y⟩ => ?_⟩
  rw [mem_graph]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨(hcons x).1 (hrefl x y h).1, (hcons y).1 (hrefl x y h).2, h⟩

/-- Total quantity as a monotonic preference relation: `x ≿ y` when `∑ y ≤ ∑ x`. -/
def sumPreference (ℓ : ℕ) : MonotonicPreference ℓ where
  toPreference :=
    { R := fun x y => ∑ i, (y : Fin ℓ → ℝ) i ≤ ∑ i, (x : Fin ℓ → ℝ) i
      complete := fun _ _ => le_total _ _
      trans := fun h1 h2 => h2.trans h1 }
  isClosed_graph := isClosed_le (by fun_prop) (by fun_prop)
  strictPref_of_lt x y hle hne := by
    refine ⟨Finset.sum_le_sum fun i _ => hle i, fun h => hne (Subtype.ext ?_)⟩
    exact funext fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).1
      (le_antisymm (Finset.sum_le_sum fun i _ => hle i) h) i (Finset.mem_univ i)

-- With total-quantity preferences, a single agent's endowment is a Walrasian allocation at
-- equal prices.
example (e : Commodity 2) :
    IsWalrasianAllocation (Measure.dirac ())
      (fun _ => ((⟨sumPreference 2, e⟩ : MonotonicPreference 2 × Commodity 2) :
        Characteristics 2)) (fun _ => e) := by
  refine ⟨integrable_const _, measurable_const, integrable_const _, fun _ => 1,
    fun _ => zero_le_one, ?_,
    Filter.Eventually.of_forall fun _ => ?_, rfl⟩
  · intro h
    simpa using congrFun h 0
  · refine ⟨⟨e.2, le_of_eq rfl⟩, fun x hx hs => hs.2 ?_⟩
    obtain ⟨-, hx⟩ := hx
    simpa [Characteristics.pref, Characteristics.endowment, sumPreference, dotProduct] using hx

-- Lebesgue measure on `[0, 1]` has no atoms: `t ↦ μ(A ∩ (-∞, t])` is 1-Lipschitz, so it takes
-- the value `μ(A)/2`.
private theorem noAtoms_volume_restrict_Icc : NoAtoms (volume.restrict (Icc (0 : ℝ) 1)) := by
  set μ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  refine noAtoms_iff_forall_exists.2 fun A hA hpos => ?_
  set φ : ℝ → ℝ := fun t => μ.real (A ∩ Iic t) with hφ
  have hup : ∀ s t, s ≤ t → φ t ≤ φ s + (t - s) := by
    intro s t hst
    have hsub : A ∩ Iic t ⊆ (A ∩ Iic s) ∪ Ioc s t := by
      rintro x ⟨hxA, hxt⟩
      by_cases hxs : x ≤ s
      · exact Or.inl ⟨hxA, hxs⟩
      · exact Or.inr ⟨lt_of_not_ge hxs, hxt⟩
    have h1 : μ.real (Ioc s t) ≤ t - s := by
      have : μ.real (Ioc s t) ≤ volume.real (Ioc s t) := by
        rw [hμ, measureReal_restrict_apply measurableSet_Ioc]
        exact measureReal_mono inter_subset_left (by simp)
      simpa [Real.volume_real_Ioc_of_le hst] using this
    calc φ t ≤ μ.real (A ∩ Iic s ∪ Ioc s t) := measureReal_mono hsub
      _ ≤ μ.real (A ∩ Iic s) + μ.real (Ioc s t) := measureReal_union_le _ _
      _ ≤ φ s + (t - s) := by rw [hφ]; linarith
  have hmono : Monotone φ := fun s t h =>
    measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 h))
  have hcont : Continuous φ := by
    refine (LipschitzWith.of_dist_le_mul fun s t => ?_).continuous (K := 1)
    rcases le_total s t with h | h
    · have := hup s t h; have := hmono h
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm,
        abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have := hup t s h; have := hmono h
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
  have h0 : φ (-1) = 0 := by
    have : A ∩ Iic (-1 : ℝ) ∩ Icc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.2, h.2.1]
    show μ.real (A ∩ Iic (-1)) = 0
    rw [hμ, measureReal_restrict_apply (hA.inter measurableSet_Iic), this, measureReal_empty]
  have h2 : φ 2 = μ.real A := by
    have : A ∩ Iic (2 : ℝ) ∩ Icc 0 1 = A ∩ Icc 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith [h3.2]⟩, h3⟩
    show μ.real (A ∩ Iic 2) = μ.real A
    rw [hμ, measureReal_restrict_apply (hA.inter measurableSet_Iic), this,
      measureReal_restrict_apply hA]
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2) hcont.continuousOn
    (show μ.real A / 2 ∈ Icc (φ (-1)) (φ 2) from ⟨by rw [h0]; positivity, by rw [h2]; linarith⟩)
  refine ⟨A ∩ Iic t, inter_subset_left, hA.inter measurableSet_Iic, ?_, ?_⟩
  · have : 0 < μ.real (A ∩ Iic t) := by rw [show μ.real (A ∩ Iic t) = φ t from rfl, ht]; positivity
    exact (ENNReal.toReal_pos_iff.1 this).1
  · have : μ.real (A ∩ Iic t) < μ.real A := by
      rw [show μ.real (A ∩ Iic t) = φ t from rfl, ht]; linarith
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this

-- The completed Lebesgue measure on `[0, 1]` is an agent and characteristic type space, with the
-- completed σ-algebra for both `F` and `G`: it is generated by the countably many sets that
-- generate the Borel sets together with the null sets.
theorem isAgentAndTypeSpace_completion :
    IsAgentAndTypeSpace (volume.restrict (Icc (0 : ℝ) 1)).completion
      (inferInstance :
        MeasurableSpace (NullMeasurableSpace ℝ (volume.restrict (Icc (0 : ℝ) 1)))) := by
  set μ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hμ1 : μ univ = 1 := by simp [hμ]
  have hna := noAtoms_volume_restrict_Icc
  refine ⟨⟨hμ1⟩, inferInstance, noAtoms_iff_forall_exists.2 fun s hs hpos => ?_, le_rfl,
    MeasurableSpace.countableGeneratingSet ℝ,
    MeasurableSpace.countable_countableGeneratingSet, le_antisymm (fun s hs => ?_)
    (MeasurableSpace.generateFrom_le fun s hs => ?_)⟩
  · obtain ⟨t, hts, ht, ht0, hts'⟩ :=
      NoAtoms.exists_measurable_subset_lt₀ (α := ℝ) (μ := μ) (s := s) hs hpos
    exact ⟨t, hts, ht.nullMeasurableSet, ht0, hts'⟩
  · obtain ⟨t, hst, ht, hts⟩ :=
      NullMeasurableSet.exists_measurable_superset_ae_eq (α := ℝ) (μ := μ) (s := s) hs
    have hnull : μ (t \ s) = 0 := (ae_eq_set.1 hts).1
    have hgen : MeasurableSet[MeasurableSpace.generateFrom
        (MeasurableSpace.countableGeneratingSet ℝ ∪ {N | μ.completion N = 0})] t := by
      refine MeasurableSpace.generateFrom_mono subset_union_left _ ?_
      rwa [MeasurableSpace.generateFrom_countableGeneratingSet]
    have hdiff : MeasurableSet[MeasurableSpace.generateFrom
        (MeasurableSpace.countableGeneratingSet ℝ ∪ {N | μ.completion N = 0})] (t \ s) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inr hnull)
    rw [← sdiff_sdiff_cancel_left hst]
    exact hgen.diff hdiff
  · rcases hs with hs | hs
    · exact (MeasurableSpace.measurableSet_countableGeneratingSet hs).nullMeasurableSet
    · exact NullMeasurableSet.of_null hs

-- A large economy exists: on that space, every agent has the total-quantity preference and the
-- endowment `1` of the single commodity.
example : IsLargeEconomy (volume.restrict (Icc (0 : ℝ) 1)).completion
    (inferInstance : MeasurableSpace (NullMeasurableSpace ℝ (volume.restrict (Icc (0 : ℝ) 1))))
    (fun _ => ((⟨sumPreference 1, ⟨fun _ => 1, fun _ => zero_le_one⟩⟩ :
      MonotonicPreference 1 × Commodity 1) : Characteristics 1)) := by
  have h := isAgentAndTypeSpace_completion
  have := h.1
  refine ⟨le_rfl, h, measurable_const, integrable_const _, fun i => ?_⟩
  simp [Characteristics.endowment]

-- The hypotheses of the closed graph property can hold: the uniform measures on `Fin (k + 1)`
-- and the constant economies `E_k = E = c` have atoms of size `1 / (k + 1)`, the distribution of
-- characteristics `δ_c` and the mean endowment of `c`.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Characteristics ℓ) :
    let Pk : ∀ k, Measure (Fin (k + 1)) := fun _ => Measure.uniformOfFinset Finset.univ
    (∀ k, IsProbabilityMeasure (Pk k)) ∧
      Filter.Tendsto (fun k => ⨆ ω, Pk k {ω}) Filter.atTop (nhds 0) ∧
      (∀ g : Characteristics ℓ →ᵇ ℝ, Filter.Tendsto
        (fun k => ∫ x, g x ∂((Pk k).map fun _ => c)) Filter.atTop
        (nhds (∫ x, g x ∂(P.map fun _ => c)))) ∧
      Filter.Tendsto (fun k => ∫ _ω, c.endowment ∂Pk k) Filter.atTop
        (nhds (∫ _ω, c.endowment ∂P)) := by
  intro Pk
  have hprob : ∀ k, IsProbabilityMeasure (Pk k) := fun k =>
    ⟨by simp [Pk, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩
  have hsing : ∀ k (ω : Fin (k + 1)), Pk k {ω} = ((k : ENNReal) + 1)⁻¹ := by
    intro k ω
    simp [Pk]
  refine ⟨hprob, ?_, fun g => ?_, ?_⟩
  · simp only [hsing, ciSup_const]
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  · simp [Measure.map_const, measure_univ]
  · simp [measureReal_def, measure_univ]

end Domains.Economics.LargeEconomy.Tests
