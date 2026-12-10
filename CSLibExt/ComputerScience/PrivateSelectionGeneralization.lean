/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Differentially private selection generalizes in expectation

The empirical value of a statistic selected by a differentially private algorithm is close to
its population value in expectation, up to `e^ε - 1 + δ`. The definitions are those of
`CSLibExt.Crypto.Privacy.Basic` (`DifferentiallyPrivate`, `hammingAdj`).

* `differentiallyPrivate_selection_generalizes_in_expectation`: generalization in expectation
  for an `(ε, δ)`-differentially private Markov kernel selecting `[0, 1]`-valued queries
  (C. Dwork, V. Feldman, M. Hardt, T. Pitassi, O. Reingold and A. Roth, *Preserving
  Statistical Validity in Adaptive Data Analysis*, STOC 2015, arXiv:1411.2664; R. Bassily,
  K. Nissim, A. Smith, T. Steinke, U. Stemmer and J. Ullman, *Algorithmic Stability for
  Adaptive Data Analysis*, STOC 2016, arXiv:1511.02513).

The proof compares, for each coordinate `i`, the empirical mean at `i` with the population
mean: resampling coordinate `i` preserves the product measure, while differential privacy
bounds the change of the kernel mean under the resampling. Private helpers below establish
integrability and range facts for `[0, 1]`-valued integrands, the layer-cake expectation bound
implied by differential privacy, the resampling identity, and measurability of the kernel
means.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- A `[0, 1]`-valued measurable function is integrable under a probability measure. -/
private theorem integrable_of_mem_Icc01 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (h : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : Integrable f μ :=
  Integrable.of_mem_Icc 0 1 hf.aemeasurable (Filter.Eventually.of_forall h)

/-- The integral of a `[0, 1]`-valued measurable function under a probability measure lies in
`[0, 1]`. -/
private theorem integral_mem_Icc01 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (h : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : ∫ a, f a ∂μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hInt : Integrable f μ := integrable_of_mem_Icc01 hf h
  have h1Int : Integrable (fun _ : α ↦ (1 : ℝ)) μ := integrable_const 1
  refine Set.mem_Icc.mpr ⟨?_, ?_⟩
  · exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun a ↦ (Set.mem_Icc.mp (h a)).1)
  · calc ∫ a, f a ∂μ ≤ ∫ a, (1 : ℝ) ∂μ :=
          integral_mono_ae hInt h1Int
            (Filter.Eventually.of_forall fun a ↦ (Set.mem_Icc.mp (h a)).2)
      _ = 1 := by simp [integral_const, probReal_univ]

/-- Layer-cake step: an exponential-plus-additive bound on events implies the same bound on
the lower integral of a `[0, 1]`-valued function. This adapts the private
`lintegral_le_of_forall_measurableSet` of `CSLibExt.Crypto.Privacy.Basic`, restated here since
a private declaration cannot be imported. -/
private theorem lintegral_ofReal_le_of_event_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}
    (h : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal (Real.exp ε) * ν S + δ)
    {g : Ω → ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hg1 : ∀ ω, g ω ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ
      ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ ω, ENNReal.ofReal (g ω) ∂ν + δ := by
  have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] g := Filter.Eventually.of_forall hg0
  have h0' : (0 : Ω → ℝ) ≤ᵐ[ν] g := Filter.Eventually.of_forall hg0
  rw [lintegral_eq_lintegral_meas_lt μ h0 hg.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν h0' hg.aemeasurable]
  have hpt : ∀ t : ℝ,
      μ {a | t < g a} ≤ ENNReal.ofReal (Real.exp ε) * ν {a | t < g a}
        + (Set.Iio (1 : ℝ)).indicator (fun _ ↦ δ) t := by
    intro t
    by_cases ht : t < 1
    · simpa [Set.indicator_of_mem (show t ∈ Set.Iio (1 : ℝ) from ht)] using
        h _ (measurableSet_lt measurable_const hg)
    · have hempty : {a | t < g a} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro a
        simp only [Set.mem_ofPred_eq, not_lt]
        exact (hg1 a).trans (not_lt.mp ht)
      simp [hempty]
  calc ∫⁻ t in Set.Ioi 0, μ {a | t < g a}
      ≤ ∫⁻ t in Set.Ioi 0, (ENNReal.ofReal (Real.exp ε) * ν {a | t < g a}
          + (Set.Iio (1 : ℝ)).indicator (fun _ ↦ δ) t) :=
        lintegral_mono fun t ↦ hpt t
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Set.Ioi 0, ν {a | t < g a}) +
          ∫⁻ t in Set.Ioi 0, (Set.Iio (1 : ℝ)).indicator (fun _ ↦ δ) t := by
        have hm : Measurable fun t : ℝ ↦ ν {a | t < g a} :=
          Antitone.measurable fun s t hst ↦ measure_mono fun a (ha : t < g a) ↦
            (show s < g a from lt_of_le_of_lt hst ha)
        rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Set.Ioi 0, ν {a | t < g a}) + δ := by
        gcongr
        rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
        calc δ * volume (Set.Iio (1 : ℝ) ∩ Set.Ioi 0) ≤ δ * 1 := by
              gcongr
              rw [Set.Iio_inter_Ioi, Real.volume_Ioo]
              simp
          _ = δ := mul_one δ

/-- For adjacent `x`, `y` with `M x`, `M y` probability measures and `δ ≠ ⊤`, an
`(ε, δ)`-differentially private `M` satisfies `∫ f ∂(M x) ≤ e^ε ∫ f ∂(M y) + δ.toReal`
for measurable `[0, 1]`-valued `f`. -/
private theorem dp_integral_le {X Ω : Type*} [MeasurableSpace Ω] {Adj : X → X → Prop}
    {M : X → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞} {x y : X}
    (hM : DifferentiallyPrivate Adj M ε δ) (hxy : Adj x y)
    [IsProbabilityMeasure (M x)] [IsProbabilityMeasure (M y)]
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1)
    (hδ : δ ≠ ⊤) :
    ∫ ω, f ω ∂(M x) ≤ Real.exp ε * ∫ ω, f ω ∂(M y) + δ.toReal := by
  have hxInt : Integrable f (M x) :=
    integrable_of_mem_Icc01 hf (fun ω ↦ Set.mem_Icc.mpr ⟨hf0 ω, hf1 ω⟩)
  have hyInt : Integrable f (M y) :=
    integrable_of_mem_Icc01 hf (fun ω ↦ Set.mem_Icc.mpr ⟨hf0 ω, hf1 ω⟩)
  have hx0 : 0 ≤ ∫ ω, f ω ∂(M x) :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall hf0)
  have hy0 : 0 ≤ ∫ ω, f ω ∂(M y) :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall hf0)
  have key := lintegral_ofReal_le_of_event_bound (hM hxy) hf hf0 hf1
  rw [← ofReal_integral_eq_lintegral_ofReal hxInt (Filter.Eventually.of_forall hf0),
    ← ofReal_integral_eq_lintegral_ofReal hyInt (Filter.Eventually.of_forall hf0)] at key
  have hfin : ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (∫ ω, f ω ∂(M y)) + δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      hδ⟩
  have hle : (ENNReal.ofReal (∫ ω, f ω ∂(M x))).toReal
      ≤ (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (∫ ω, f ω ∂(M y)) + δ).toReal :=
    (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr key
  calc ∫ ω, f ω ∂(M x) = (ENNReal.ofReal (∫ ω, f ω ∂(M x))).toReal :=
        (ENNReal.toReal_ofReal hx0).symm
    _ ≤ (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (∫ ω, f ω ∂(M y)) + δ).toReal := hle
    _ ≤ (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (∫ ω, f ω ∂(M y))).toReal
          + δ.toReal := ENNReal.toReal_add_le
    _ = Real.exp ε * ∫ ω, f ω ∂(M y) + δ.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos ε)),
          ENNReal.toReal_ofReal hy0]

/-- Resampling one coordinate preserves the product measure: if `S ~ P ^ n` and `T ~ P` is
independent, then `S[i := T] ~ P ^ n`. -/
private theorem resample_update_map_pi {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
    [IsProbabilityMeasure P] {n : ℕ} (i : Fin n) :
    ((Measure.pi fun _ : Fin n ↦ P).prod P).map
        (fun p : (Fin n → 𝒳) × 𝒳 ↦ Function.update p.1 i p.2)
      = Measure.pi fun _ : Fin n ↦ P := by
  have hπ : Measurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ Function.update p.1 i p.2) :=
    measurable_update' (a := i)
  symm
  refine MeasureTheory.Measure.pi_eq_generateFrom (μ := fun _ : Fin n ↦ P)
    (C := fun _ ↦ {s : Set 𝒳 | MeasurableSet s}) ?_ ?_ ?_ ?_
  · intro j
    exact MeasurableSpace.generateFrom_measurableSet
  · intro j s hs t ht _
    exact MeasurableSet.inter hs ht
  · intro j
    refine ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, fun k ↦ ?_, ?_⟩
    · simp only [measure_univ]
      exact ENNReal.one_lt_top
    · exact Set.iUnion_const Set.univ
  · intro s hs
    rw [Measure.map_apply hπ (MeasurableSet.univ_pi fun j ↦ hs j)]
    have hpre : (fun p : (Fin n → 𝒳) × 𝒳 ↦ Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
        = {S : Fin n → 𝒳 | ∀ j, j ≠ i → S j ∈ s j} ×ˢ s i := by
      ext ⟨S, T⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_prod, Set.mem_ofPred_eq,
        forall_true_left]
      constructor
      · intro h
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · have hSi := h j
          rw [Function.update_of_ne hj] at hSi
          exact hSi
        · have hTi := h i
          rw [Function.update_self] at hTi
          exact hTi
      · rintro ⟨hS, hT⟩ j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact hT
        · rw [Function.update_of_ne hj]
          exact hS j hj
    rw [hpre, Measure.prod_prod]
    have hpart : {S : Fin n → 𝒳 | ∀ j, j ≠ i → S j ∈ s j}
        = Set.univ.pi (fun j ↦ if j = i then Set.univ else s j) := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro hS j
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left rfl]
          exact Set.mem_univ _
        · rw [ite_eq_right hj]
          exact hS j hj
      · intro h j hj
        have hSj := h j
        rw [ite_eq_right hj] at hSj
        exact hSj
    have hpi : (Measure.pi fun _ : Fin n ↦ P)
          (Set.univ.pi (fun j ↦ if j = i then Set.univ else s j))
        = ∏ j, P (if j = i then Set.univ else s j) :=
      Measure.pi_pi (fun _ : Fin n ↦ P) (fun j ↦ if j = i then Set.univ else s j)
    rw [hpart, hpi]
    have h1 : (∏ j, P (if j = i then Set.univ else s j))
        = ∏ j ∈ Finset.univ.erase i, P (s j) := by
      have h : P (if i = i then Set.univ else s i)
            * ∏ x ∈ Finset.univ.erase i, P (if x = i then Set.univ else s x)
          = ∏ x ∈ Finset.univ, P (if x = i then Set.univ else s x) :=
        Finset.mul_prod_erase Finset.univ (fun j ↦ P (if j = i then Set.univ else s j))
          (Finset.mem_univ i)
      have hi1 : P (if i = i then Set.univ else s i) = 1 := by simp [measure_univ]
      rw [hi1, one_mul] at h
      rw [← h]
      have hpt : ∀ j ∈ Finset.univ.erase i,
          P (if j = i then Set.univ else s j) = P (s j) := by
        intro j hj
        rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
      exact Finset.prod_congr rfl hpt
    have h2 : (∏ j, P (s j)) = P (s i) * ∏ j ∈ Finset.univ.erase i, P (s j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ P (s j)) (Finset.mem_univ i)).symm
    rw [h1, h2]
    exact mul_comm _ _

/-- Joint measurability of the kernel mean `(D, x) ↦ E_{q ~ A D}[φ_q x]`. -/
private theorem stronglyMeasurable_kernelMean {𝒳 Q : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Q] {n : ℕ} (A : Kernel (Fin n → 𝒳) Q) [IsMarkovKernel A]
    (φ : Q → 𝒳 → ℝ) (hφ : Measurable (Function.uncurry φ)) :
    StronglyMeasurable (fun p : (Fin n → 𝒳) × 𝒳 ↦ ∫ q, φ q p.2 ∂(A p.1)) := by
  have hfst : Measurable (Prod.fst : (Fin n → 𝒳) × 𝒳 → (Fin n → 𝒳)) := measurable_fst
  have hF : StronglyMeasurable (fun pq : ((Fin n → 𝒳) × 𝒳) × Q ↦ φ pq.2 pq.1.2) :=
    (hφ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
  have h := hF.integral_kernel_prod_right' (κ := A.comap _ hfst)
  simpa [Kernel.comap_apply] using h

/-- Measurability of the resampled kernel mean `(S, T) ↦ E_{q ~ A(S[i := T])}[φ_q T]`. -/
private theorem stronglyMeasurable_kernelMean_update {𝒳 Q : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Q] {n : ℕ} (A : Kernel (Fin n → 𝒳) Q) [IsMarkovKernel A]
    (φ : Q → 𝒳 → ℝ) (hφ : Measurable (Function.uncurry φ)) (i : Fin n) :
    StronglyMeasurable
      (fun p : (Fin n → 𝒳) × 𝒳 ↦ ∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2))) :=
  (stronglyMeasurable_kernelMean A φ hφ).comp_measurable
    ((measurable_update' (a := i)).prodMk measurable_snd)

/-- Measurability of the population mean `p ↦ E_{z ~ P}[φ_{p.2} z]`. -/
private theorem stronglyMeasurable_popMean {𝒳 Q : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Q] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}
    (φ : Q → 𝒳 → ℝ) (hφ : Measurable (Function.uncurry φ)) :
    StronglyMeasurable (fun p : (Fin n → 𝒳) × Q ↦ ∫ z, φ p.2 z ∂P) := by
  have hF : StronglyMeasurable (fun pz : ((Fin n → 𝒳) × Q) × 𝒳 ↦ φ pz.1.2 pz.2) :=
    (hφ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have h := hF.integral_kernel_prod_right' (κ := Kernel.const ((Fin n → 𝒳) × Q) P)
  simpa [Kernel.const_apply] using h

/-- Measurability of the query evaluated at one coordinate, `(S, q) ↦ φ_q (S i)`. -/
private theorem measurable_queryAt {𝒳 Q : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Q]
    {n : ℕ} (φ : Q → 𝒳 → ℝ) (hφ : Measurable (Function.uncurry φ)) (i : Fin n) :
    Measurable (fun p : (Fin n → 𝒳) × Q ↦ φ p.2 (p.1 i)) :=
  hφ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

/-- **Generalization in expectation of differentially private selection.** Let `P` be a
probability distribution on `𝒳`, let the data set `S` consist of `n > 0` independent samples
from `P`, and let the analyst's algorithm `A`, a Markov kernel from data sets to a space `Q`
of queries `φ q : 𝒳 → [0, 1]`, be `(ε, δ)`-differentially private for data sets differing in
one element, with `0 ≤ ε` and `δ ≠ ⊤`. Then the empirical mean of the selected query is close
to its population mean in expectation, over both `S` and the randomness of `A`:
`|E[(1/n) ∑ i, φ q (S i)] - E[E_P[φ q]]| ≤ e^ε - 1 + δ` (C. Dwork, V. Feldman, M. Hardt,
T. Pitassi, O. Reingold and A. Roth, *Preserving Statistical Validity in Adaptive Data
Analysis*, STOC 2015, arXiv:1411.2664; R. Bassily, K. Nissim, A. Smith, T. Steinke,
U. Stemmer and J. Ullman, *Algorithmic Stability for Adaptive Data Analysis*, STOC 2016,
arXiv:1511.02513). Dwork et al. work over a discrete universe (arXiv:1411.2664v3, §2, with
the bound in §2.1, Corollary 7) and Bassily et al. over a finite universe (arXiv:1511.02513v1,
§1.1, with the bound in §3.1, Lemma 3.1); an arbitrary measurable space `𝒳` is this
formalization's extension. Taking the queries from a measurable space `Q`, with `φ` jointly
measurable, is also this formalization's choice; the sources let the algorithm output any
function from `𝒳` to `[0, 1]`. -/
public theorem differentiallyPrivate_selection_generalizes_in_expectation
    {𝒳 Q : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Q]
    {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (A : Kernel (Fin n → 𝒳) Q) [IsMarkovKernel A] (φ : Q → 𝒳 → ℝ)
    (hφ : Measurable (Function.uncurry φ)) (hφ01 : ∀ q z, φ q z ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε) (hδ : δ ≠ ⊤)
    (hA : DifferentiallyPrivate hammingAdj (fun S ↦ A S) ε δ) :
    |∫ p, ((1 / n : ℝ) * ∑ i, φ p.2 (p.1 i)) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)
      - ∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)|
      ≤ Real.exp ε - 1 + δ.toReal
    := by
  have hcoord : ∀ i : Fin n,
      |∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)
        - ∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)|
        ≤ Real.exp ε - 1 + δ.toReal := by
    intro i
    have hfi : Measurable (fun p : (Fin n → 𝒳) × Q ↦ φ p.2 (p.1 i)) :=
      measurable_queryAt φ hφ i
    have hfi01 : ∀ p : (Fin n → 𝒳) × Q, φ p.2 (p.1 i) ∈ Set.Icc (0 : ℝ) 1 :=
      fun p ↦ hφ01 p.2 (p.1 i)
    have hgi : StronglyMeasurable (fun p : (Fin n → 𝒳) × Q ↦ ∫ z, φ p.2 z ∂P) :=
      stronglyMeasurable_popMean (P := P) φ hφ
    have hgiM : Measurable (fun p : (Fin n → 𝒳) × Q ↦ ∫ z, φ p.2 z ∂P) := hgi.measurable
    have hgi01 : ∀ p : (Fin n → 𝒳) × Q, (∫ z, φ p.2 z ∂P) ∈ Set.Icc (0 : ℝ) 1 := by
      intro p
      have hmap : Measurable (fun z : 𝒳 ↦ (p.2, z)) :=
        measurable_const.prodMk measurable_id
      exact integral_mem_Icc01 (μ := P) (hφ.comp hmap) (fun z ↦ hφ01 p.2 z)
    have hJ01 : ∀ p : (Fin n → 𝒳) × 𝒳,
        (∫ q, φ q p.2 ∂(A p.1)) ∈ Set.Icc (0 : ℝ) 1 := by
      intro p
      have hmap : Measurable (fun q : Q ↦ (q, p.2)) :=
        measurable_id.prodMk measurable_const
      exact integral_mem_Icc01 (μ := A p.1) (hφ.comp hmap) (fun q ↦ hφ01 q p.2)
    have hJ'01 : ∀ p : (Fin n → 𝒳) × 𝒳,
        (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2))) ∈ Set.Icc (0 : ℝ) 1 := by
      intro p
      have hmap : Measurable (fun q : Q ↦ (q, p.2)) :=
        measurable_id.prodMk measurable_const
      exact integral_mem_Icc01 (μ := A (Function.update p.1 i p.2)) (hφ.comp hmap)
        (fun q ↦ hφ01 q p.2)
    have hJInt : Integrable (fun p : (Fin n → 𝒳) × 𝒳 ↦ ∫ q, φ q p.2 ∂(A p.1))
        ((Measure.pi fun _ : Fin n ↦ P).prod P) :=
      integrable_of_mem_Icc01 (μ := (Measure.pi fun _ : Fin n ↦ P).prod P)
        (stronglyMeasurable_kernelMean A φ hφ).measurable hJ01
    have hJ'Int : Integrable
        (fun p : (Fin n → 𝒳) × 𝒳 ↦ ∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
        ((Measure.pi fun _ : Fin n ↦ P).prod P) :=
      integrable_of_mem_Icc01 (μ := (Measure.pi fun _ : Fin n ↦ P).prod P)
        (stronglyMeasurable_kernelMean_update A φ hφ i).measurable hJ'01
    have hLHS : (∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        = ∫ S', (∫ q, φ q (S' i) ∂(A S')) ∂(Measure.pi fun _ : Fin n ↦ P) := by
      have hfiInt : Integrable (fun p : (Fin n → 𝒳) × Q ↦ φ p.2 (p.1 i))
          ((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A) :=
        integrable_of_mem_Icc01 (μ := (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A) hfi hfi01
      exact integral_compProd hfiInt
    have hPOPeq : (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        = ∫ p : (Fin n → 𝒳) × 𝒳, (∫ q, φ q p.2 ∂(A p.1))
          ∂((Measure.pi fun _ : Fin n ↦ P).prod P) := by
      have hgiInt : Integrable (fun p : (Fin n → 𝒳) × Q ↦ ∫ z, φ p.2 z ∂P)
          ((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A) :=
        integrable_of_mem_Icc01 (μ := (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A) hgiM hgi01
      have e1 : (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
          = ∫ S, (∫ q, (∫ z, φ q z ∂P) ∂(A S)) ∂(Measure.pi fun _ : Fin n ↦ P) :=
        integral_compProd hgiInt
      have e2 : (∫ p : (Fin n → 𝒳) × 𝒳, (∫ q, φ q p.2 ∂(A p.1))
            ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
          = ∫ S, (∫ T, (∫ q, φ q T ∂(A S)) ∂P) ∂(Measure.pi fun _ : Fin n ↦ P) :=
        integral_prod (fun p : (Fin n → 𝒳) × 𝒳 ↦ ∫ q, φ q p.2 ∂(A p.1)) hJInt
      rw [e1, e2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
      have hSwapInt : Integrable (Function.uncurry (fun T q ↦ φ q T))
          (P.prod (A S)) := by
        have hmap : Measurable (fun p : 𝒳 × Q ↦ (p.2, p.1)) :=
          measurable_snd.prodMk measurable_fst
        exact integrable_of_mem_Icc01 (μ := P.prod (A S)) (hφ.comp hmap)
          (fun p ↦ hφ01 p.2 p.1)
      have hSwap : (∫ T, (∫ q, φ q T ∂(A S)) ∂P) = ∫ q, (∫ T, φ q T ∂P) ∂(A S) :=
        integral_integral_swap (f := fun T q ↦ φ q T) hSwapInt
      change (∫ q, (∫ z, φ q z ∂P) ∂(A S)) = ∫ T, (∫ q, φ q T ∂(A S)) ∂P
      rw [hSwap]
    have hCoup : (∫ S', (∫ q, φ q (S' i) ∂(A S')) ∂(Measure.pi fun _ : Fin n ↦ P))
        = ∫ p : (Fin n → 𝒳) × 𝒳, (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
          ∂((Measure.pi fun _ : Fin n ↦ P).prod P) := by
      have hres : ((Measure.pi fun _ : Fin n ↦ P).prod P).map
            (fun p : (Fin n → 𝒳) × 𝒳 ↦ Function.update p.1 i p.2)
          = Measure.pi fun _ : Fin n ↦ P :=
        resample_update_map_pi i
      have e1 : (∫ S', (∫ q, φ q (S' i) ∂(A S')) ∂(Measure.pi fun _ : Fin n ↦ P))
          = ∫ D, (∫ q, φ q (D i) ∂(A D)) ∂(((Measure.pi fun _ : Fin n ↦ P).prod P).map
            (fun p : (Fin n → 𝒳) × 𝒳 ↦ Function.update p.1 i p.2)) :=
        (congrArg (fun ν : Measure (Fin n → 𝒳) ↦
          ∫ S', (∫ q, φ q (S' i) ∂(A S')) ∂ν) hres).symm
      have e2 : (∫ D, (∫ q, φ q (D i) ∂(A D)) ∂(((Measure.pi fun _ : Fin n ↦ P).prod P).map
              (fun p : (Fin n → 𝒳) × 𝒳 ↦ Function.update p.1 i p.2)))
          = ∫ p : (Fin n → 𝒳) × 𝒳,
            (∫ q, φ q ((Function.update p.1 i p.2) i) ∂(A (Function.update p.1 i p.2)))
            ∂((Measure.pi fun _ : Fin n ↦ P).prod P) :=
        integral_map (measurable_update' (a := i)).aemeasurable
          ((stronglyMeasurable_kernelMean A φ hφ).comp_measurable
            (measurable_id.prodMk (measurable_pi_apply i))).aestronglyMeasurable
      have e3 : (∫ p : (Fin n → 𝒳) × 𝒳,
            (∫ q, φ q ((Function.update p.1 i p.2) i) ∂(A (Function.update p.1 i p.2)))
            ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
          = ∫ p : (Fin n → 𝒳) × 𝒳, (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
            ∂((Measure.pi fun _ : Fin n ↦ P).prod P) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        change (∫ q, φ q ((Function.update p.1 i p.2) i) ∂(A (Function.update p.1 i p.2)))
          = ∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2))
        rw [Function.update_self i p.2 p.1]
      rw [e1, e2, e3]
    have hLi01 : (∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        ∈ Set.Icc (0 : ℝ) 1 :=
      integral_mem_Icc01 (μ := (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A) hfi hfi01
    have hPOP01 : (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        ∈ Set.Icc (0 : ℝ) 1 :=
      integral_mem_Icc01 (μ := (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A) hgiM hgi01
    have hbound1 : (∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        ≤ Real.exp ε * (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
          + δ.toReal := by
      rw [hLHS, hCoup, hPOPeq]
      have hpt : ∀ p : (Fin n → 𝒳) × 𝒳,
          (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
            ≤ Real.exp ε * (∫ q, φ q p.2 ∂(A p.1)) + δ.toReal := by
        intro p
        have hmap : Measurable (fun q : Q ↦ (q, p.2)) :=
          measurable_id.prodMk measurable_const
        refine dp_integral_le (x := Function.update p.1 i p.2) (y := p.1) hA ?_ (hφ.comp hmap)
          (fun q ↦ (Set.mem_Icc.mp (hφ01 q p.2)).1)
          (fun q ↦ (Set.mem_Icc.mp (hφ01 q p.2)).2) hδ
        exact Or.inr ⟨i, fun j hj ↦ Function.update_of_ne hj p.2 p.1⟩
      have hIntRHS : Integrable
          (fun p : (Fin n → 𝒳) × 𝒳 ↦ Real.exp ε * (∫ q, φ q p.2 ∂(A p.1)) + δ.toReal)
          ((Measure.pi fun _ : Fin n ↦ P).prod P) :=
        (hJInt.const_mul (Real.exp ε)).add (integrable_const δ.toReal)
      have hptAe : (fun p : (Fin n → 𝒳) × 𝒳 ↦
            ∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
          ≤ᵐ[(Measure.pi fun _ : Fin n ↦ P).prod P]
          (fun p : (Fin n → 𝒳) × 𝒳 ↦ Real.exp ε * (∫ q, φ q p.2 ∂(A p.1)) + δ.toReal) :=
        Filter.Eventually.of_forall hpt
      calc (∫ p : (Fin n → 𝒳) × 𝒳, (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
              ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
          ≤ ∫ p : (Fin n → 𝒳) × 𝒳,
            (Real.exp ε * (∫ q, φ q p.2 ∂(A p.1)) + δ.toReal)
            ∂((Measure.pi fun _ : Fin n ↦ P).prod P) :=
            integral_mono_ae hJ'Int hIntRHS hptAe
        _ = Real.exp ε * (∫ p : (Fin n → 𝒳) × 𝒳, (∫ q, φ q p.2 ∂(A p.1))
              ∂((Measure.pi fun _ : Fin n ↦ P).prod P)) + δ.toReal := by
            have e1 : (∫ p : (Fin n → 𝒳) × 𝒳,
                  (Real.exp ε * (∫ q, φ q p.2 ∂(A p.1)) + δ.toReal)
                  ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
                = (∫ p : (Fin n → 𝒳) × 𝒳, Real.exp ε * (∫ q, φ q p.2 ∂(A p.1))
                  ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
                  + ∫ p : (Fin n → 𝒳) × 𝒳, δ.toReal ∂((Measure.pi fun _ : Fin n ↦ P).prod P) :=
              integral_add (hJInt.const_mul (Real.exp ε)) (integrable_const δ.toReal)
            have e2 : (∫ p : (Fin n → 𝒳) × 𝒳, Real.exp ε * (∫ q, φ q p.2 ∂(A p.1))
                  ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
                = Real.exp ε * (∫ p : (Fin n → 𝒳) × 𝒳, (∫ q, φ q p.2 ∂(A p.1))
                  ∂((Measure.pi fun _ : Fin n ↦ P).prod P)) :=
              integral_const_mul (Real.exp ε) _
            have e3 : (∫ p : (Fin n → 𝒳) × 𝒳, δ.toReal
                ∂((Measure.pi fun _ : Fin n ↦ P).prod P)) = δ.toReal := by
              simp [integral_const, probReal_univ]
            rw [e1, e2, e3]
    have hbound2 : (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        ≤ Real.exp ε * (∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
          + δ.toReal := by
      rw [hPOPeq, hLHS, hCoup]
      have hpt : ∀ p : (Fin n → 𝒳) × 𝒳,
          (∫ q, φ q p.2 ∂(A p.1))
            ≤ Real.exp ε * (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2))) + δ.toReal := by
        intro p
        have hmap : Measurable (fun q : Q ↦ (q, p.2)) :=
          measurable_id.prodMk measurable_const
        refine dp_integral_le (x := p.1) (y := Function.update p.1 i p.2) hA ?_
          (hφ.comp hmap) (fun q ↦ (Set.mem_Icc.mp (hφ01 q p.2)).1)
          (fun q ↦ (Set.mem_Icc.mp (hφ01 q p.2)).2) hδ
        exact Or.inr ⟨i, fun j hj ↦ (Function.update_of_ne hj p.2 p.1).symm⟩
      have hIntRHS : Integrable
          (fun p : (Fin n → 𝒳) × 𝒳 ↦
            Real.exp ε * (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2))) + δ.toReal)
          ((Measure.pi fun _ : Fin n ↦ P).prod P) :=
        (hJ'Int.const_mul (Real.exp ε)).add (integrable_const δ.toReal)
      have hptAe : (fun p : (Fin n → 𝒳) × 𝒳 ↦ ∫ q, φ q p.2 ∂(A p.1))
          ≤ᵐ[(Measure.pi fun _ : Fin n ↦ P).prod P]
          (fun p : (Fin n → 𝒳) × 𝒳 ↦
            Real.exp ε * (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2))) + δ.toReal) :=
        Filter.Eventually.of_forall hpt
      calc (∫ p : (Fin n → 𝒳) × 𝒳, (∫ q, φ q p.2 ∂(A p.1))
              ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
          ≤ ∫ p : (Fin n → 𝒳) × 𝒳,
            (Real.exp ε * (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2))) + δ.toReal)
            ∂((Measure.pi fun _ : Fin n ↦ P).prod P) :=
            integral_mono_ae hJInt hIntRHS hptAe
        _ = Real.exp ε * (∫ p : (Fin n → 𝒳) × 𝒳,
              (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
              ∂((Measure.pi fun _ : Fin n ↦ P).prod P)) + δ.toReal := by
            have e1 : (∫ p : (Fin n → 𝒳) × 𝒳,
                  (Real.exp ε * (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2))) + δ.toReal)
                  ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
                = (∫ p : (Fin n → 𝒳) × 𝒳,
                  Real.exp ε * (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
                  ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
                  + ∫ p : (Fin n → 𝒳) × 𝒳, δ.toReal ∂((Measure.pi fun _ : Fin n ↦ P).prod P) :=
              integral_add (hJ'Int.const_mul (Real.exp ε)) (integrable_const δ.toReal)
            have e2 : (∫ p : (Fin n → 𝒳) × 𝒳,
                  Real.exp ε * (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
                  ∂((Measure.pi fun _ : Fin n ↦ P).prod P))
                = Real.exp ε * (∫ p : (Fin n → 𝒳) × 𝒳,
                  (∫ q, φ q p.2 ∂(A (Function.update p.1 i p.2)))
                  ∂((Measure.pi fun _ : Fin n ↦ P).prod P)) :=
              integral_const_mul (Real.exp ε) _
            have e3 : (∫ p : (Fin n → 𝒳) × 𝒳, δ.toReal
                ∂((Measure.pi fun _ : Fin n ↦ P).prod P)) = δ.toReal := by
              simp [integral_const, probReal_univ]
            rw [e1, e2, e3]
    have he1 : (1 : ℝ) ≤ Real.exp ε := Real.one_le_exp hε
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hPOPle : (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
          ≤ 1 :=
        (Set.mem_Icc.mp hPOP01).2
      have hmul : (Real.exp ε - 1)
          * (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
          ≤ (Real.exp ε - 1) * 1 :=
        mul_le_mul_of_nonneg_left hPOPle (sub_nonneg.mpr he1)
      linarith [hbound1, hmul]
    · have hLile : (∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)) ≤ 1 :=
        (Set.mem_Icc.mp hLi01).2
      have hmul : (Real.exp ε - 1)
          * (∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
          ≤ (Real.exp ε - 1) * 1 :=
        mul_le_mul_of_nonneg_left hLile (sub_nonneg.mpr he1)
      linarith [hbound2, hmul]
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hEMP : (∫ p, ((1 / n : ℝ) * ∑ i, φ p.2 (p.1 i))
      ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
      = (1 / n : ℝ) * ∑ i, (∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)) := by
    have e1 : (∫ p, ((1 / n : ℝ) * ∑ i, φ p.2 (p.1 i))
        ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        = (1 / n : ℝ) * (∫ p, (∑ i, φ p.2 (p.1 i))
          ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)) :=
      integral_const_mul (1 / n : ℝ) _
    have e2 : (∫ p, (∑ i, φ p.2 (p.1 i)) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        = ∑ i, (∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)) :=
      integral_finsetSum Finset.univ (fun i _ ↦
        integrable_of_mem_Icc01 (μ := (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)
          (measurable_queryAt φ hφ i) (fun p ↦ hφ01 p.2 (p.1 i)))
    rw [e1, e2]
  have hPOPsum : (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
      = (1 / n : ℝ) * ∑ i : Fin n,
        (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hn0, one_mul]
  have hdiff : (∫ p, ((1 / n : ℝ) * ∑ i, φ p.2 (p.1 i))
      ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
      - (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
      = (1 / n : ℝ) * ∑ i, ((∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        - (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))) := by
    rw [hEMP]
    conv_lhs => rw [hPOPsum]
    rw [← mul_sub]
    congr 1
    exact (Finset.sum_sub_distrib
      (fun i : Fin n ↦ ∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
      (fun _ : Fin n ↦
        ∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))).symm
  rw [hdiff]
  have h1n : (0 : ℝ) ≤ 1 / n := one_div_nonneg.mpr (Nat.cast_nonneg n)
  calc |(1 / n : ℝ) * ∑ i, ((∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        - (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)))|
      = (1 / n : ℝ) * |∑ i, ((∫ p, φ p.2 (p.1 i)
          ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
          - (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A)))| := by
        rw [abs_mul, abs_of_nonneg h1n]
    _ ≤ (1 / n : ℝ) * ∑ i, |(∫ p, φ p.2 (p.1 i) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))
        - (∫ p, (∫ z, φ p.2 z ∂P) ∂((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ A))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h1n
    _ ≤ (1 / n : ℝ) * ∑ i : Fin n, (Real.exp ε - 1 + δ.toReal) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i) h1n
    _ = Real.exp ε - 1 + δ.toReal := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hn0, one_mul]

end Cslib.Crypto.Privacy
