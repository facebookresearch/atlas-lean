/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Reproduction along a uniformly sampled ancestral lineage

This module proves `uniform_ancestral_lineage_law` (Cheek–Johnston, Theorems 2.1–2.2): conditioned
on survival, the reproduction events along the ancestral lineage of a uniformly sampled extant
individual have the stated joint density in time, and they form a mixed marked Poisson process.

The proof splits the genealogy at the root, whose coordinates are independent of the i.i.d. child
subtrees, and proves a spine (many-to-one) identity by induction on the lineage length, using
`1 / n = ∫₀¹ s ^ (n - 1) ds` for the uniform sample. Summing over lengths, and symmetrizing over
the orderings of event times, identifies the law with the Poisson mixture.
-/

@[expose] public section

namespace WantedExt.Biology.UniformAncestralLineageWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- Independent lifetime and offspring coordinates at each vertex. In an address `i :: a`,
`a` is the parent and `i` is the child's index; the root is `[]`. -/
abbrev BranchingNoise := List ℕ → ℝ × ℕ

/-- For `r > 0` and probability measure `p`, independent exponential-rate-`r` lifetimes
and offspring draws of law `p`. The two coordinates at each vertex are independent as well.
Outside that parameter domain, `infinitePi` retains its totalized definition. -/
noncomputable def noiseLaw (r : ℝ) (p : Measure ℕ) : Measure BranchingNoise :=
  Measure.infinitePi (fun _ : List ℕ => (expMeasure r).prod p)

/-- Birth time, obtained by adding the lifetimes of strict ancestors. -/
def birthTime (u : BranchingNoise) : List ℕ → ℝ
  | [] => 0
  | _ :: a => birthTime u a + (u a).1

/-- Vertices actually present in the branching tree, as determined by offspring counts. -/
def isVertex (u : BranchingNoise) : List ℕ → Prop
  | [] => True
  | i :: a => isVertex u a ∧ i < (u a).2

/-- Vertices born by `T`; finiteness of this set expresses nonexplosion through `T`. -/
def bornBy (T : ℝ) (u : BranchingNoise) : Set (List ℕ) :=
  {a | isVertex u a ∧ birthTime u a ≤ T}

/-- Extant vertices, with the parent replaced by its children at the end of its lifetime.
The empty finset is a totalized value when the extant set is infinite. -/
noncomputable def extant (t : ℝ) (u : BranchingNoise) : Finset (List ℕ) := by
  classical
  let A := {a | isVertex u a ∧ birthTime u a ≤ t ∧ t < birthTime u a + (u a).1}
  exact if h : A.Finite then h.toFinset else ∅

/-- Population size in the explicitly generated tree. -/
noncomputable def population (t : ℝ) (u : BranchingNoise) : ℕ :=
  (extant t u).card

/-- A reproduction event records absolute time and offspring count. -/
abbrev ReproductionEvent := ℝ × ℕ

/-- Chronologically ordered reproduction events of the strict ancestors of a vertex. -/
def ancestralEvents (u : BranchingNoise) : List ℕ → List ReproductionEvent
  | [] => []
  | _ :: a => ancestralEvents u a ++ [(birthTime u a + (u a).1, (u a).2)]

/-- Finite event sequences, with the standard measurable structure on a dependent sum. -/
abbrev Lineage := (j : ℕ) × (Fin j → ReproductionEvent)

/-- The ancestral event sequence of a specified terminal vertex. -/
def vertexLineage (u : BranchingNoise) (a : List ℕ) : Lineage :=
  let h := ancestralEvents u a
  ⟨h.length, fun i => h.get i⟩

/-- Uniform sampling among extant vertices. Each vertex, including vertices with identical
event sequences, contributes weight `1 / population T u`; extinction gives the zero measure. -/
noncomputable def uniformLineageLaw (T : ℝ) (u : BranchingNoise) : Measure Lineage :=
  (population T u : ℝ≥0∞)⁻¹ •
    ∑ a ∈ extant T u, Measure.dirac (vertexLineage u a)

/-- An event coordinate, with a default used only outside the sequence's length. -/
def eventAt (h : Lineage) (i : ℕ) : ReproductionEvent :=
  if hi : i < h.1 then h.2 ⟨i, hi⟩ else (0, 0)

/-- The size-`k` time-dependent intensity `r * k * p_k * F_{T-t}(s)^(k-1)`, with `p_k = p.real {k}`.
-/
noncomputable def lineageIntensity (r : ℝ) (p : Measure ℕ) (F : ℝ → ℝ → ℝ)
    (T s t : ℝ) (k : ℕ) : ℝ :=
  r * k * p.real {k} * F (T - t) s ^ (k - 1)

/-- Marked intensity on `(0,T) × ℕ`, relative to Lebesgue time and counting measure on sizes, with
density `lineageIntensity r p F T s t k` at `(t, k)`. Size zero has zero intensity. The time
endpoints have no atoms. -/
noncomputable def markedIntensity (r : ℝ) (p : Measure ℕ) (F : ℝ → ℝ → ℝ)
    (T s : ℝ) : Measure ReproductionEvent :=
  ((volume.restrict (Set.Ioo 0 T)).prod (Measure.count : Measure ℕ)).withDensity
    (fun e => ENNReal.ofReal (lineageIntensity r p F T s e.1 e.2))

/-- Mixing measure with density `F_T'(s) / (1 - F_T(0))` on `(0,1)`.
Endpoint derivative values play no role in this absolutely continuous measure. -/
noncomputable def mixingLaw (F : ℝ → ℝ → ℝ) (T : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 1)).withDensity
    (fun s => ENNReal.ofReal (deriv (F T) s / (1 - F T 0)))

/-- The law of the times of exactly `j` reproduction events of the given sizes: density
`exp(-r*T)/(1-F_T(0)) * ∫₀¹ ∏ᵢ lineageIntensity r p F T s (tᵢ) (sizesᵢ) ds` on
`0 < t₁ < ⋯ < tⱼ < T`, and `0` elsewhere; for `j = 0` the domain is the singleton empty tuple. There
is no factorial because the times are ordered. -/
noncomputable def jointTimeLaw (r : ℝ) (p : Measure ℕ) (F : ℝ → ℝ → ℝ)
    (T : ℝ) (j : ℕ) (sizes : Fin j → ℕ) : Measure (Fin j → ℝ) := by
  classical
  exact (volume : Measure (Fin j → ℝ)).withDensity (fun t =>
    if (∀ i, t i ∈ Set.Ioo 0 T) ∧ StrictMono t then
      ENNReal.ofReal (Real.exp (-r * T) / (1 - F T 0) *
        ∫ s in Set.Ioo 0 1, ∏ i, lineageIntensity r p F T s (t i) (sizes i))
    else 0)

private theorem measurable_birthTime (a : List ℕ) :
    Measurable fun u : BranchingNoise => birthTime u a := by
  induction a with
  | nil => exact measurable_const
  | cons i a ih => exact ih.add ((measurable_pi_apply a).fst)

private theorem measurableSet_isVertex (a : List ℕ) :
    MeasurableSet {u : BranchingNoise | isVertex u a} := by
  induction a with
  | nil => exact MeasurableSet.univ
  | cons i a ih =>
    exact ih.inter (measurableSet_lt measurable_const (measurable_pi_apply a).snd)

private def aliveSet (x : ℝ × BranchingNoise) : Set (List ℕ) :=
  {a | isVertex x.2 a ∧ birthTime x.2 a ≤ x.1 ∧ x.1 < birthTime x.2 a + (x.2 a).1}

private theorem measurableSet_alive (a : List ℕ) :
    MeasurableSet {x | a ∈ aliveSet x} := by
  have hs : Measurable (Prod.snd : ℝ × BranchingNoise → BranchingNoise) := measurable_snd
  have hb := (measurable_birthTime a).comp hs
  have hl := ((measurable_pi_apply a).comp hs).fst
  exact ((measurableSet_isVertex a).preimage measurable_snd).inter
    ((measurableSet_le hb measurable_fst).inter (measurableSet_lt measurable_fst (hb.add hl)))

private theorem measurableSet_extant_eq (S : Finset (List ℕ)) :
    MeasurableSet {x : ℝ × BranchingNoise | extant x.1 x.2 = S} := by
  classical
  have heq (U : Finset (List ℕ)) : MeasurableSet {x | aliveSet x = (↑U : Set (List ℕ))} := by
    have h : {x | aliveSet x = (↑U : Set (List ℕ))} =
        ⋂ a : List ℕ, {x | a ∈ aliveSet x ↔ a ∈ U} := by
      ext x
      simpa only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_coe] using
        (Set.ext_iff : aliveSet x = (↑U : Set (List ℕ)) ↔ _)
    rw [h]
    apply MeasurableSet.iInter
    intro a
    by_cases ha : a ∈ U
    · simpa only [ha, iff_true] using measurableSet_alive a
    · simp only [ha, iff_false]
      exact (measurableSet_alive a).compl
  have hfinite : MeasurableSet {x | (aliveSet x).Finite} := by
    rw [show {x | (aliveSet x).Finite} =
        ⋃ U : Finset (List ℕ), {x | aliveSet x = (↑U : Set (List ℕ))} by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · exact fun h => ⟨h.toFinset, h.coe_toFinset.symm⟩
      · rintro ⟨U, hU⟩
        rw [hU]
        exact U.finite_toSet]
    exact MeasurableSet.iUnion heq
  rw [show {x : ℝ × BranchingNoise | extant x.1 x.2 = S} =
      {x | aliveSet x = (↑S : Set (List ℕ))} ∪ ({x | (aliveSet x).Finite}ᶜ ∩
        {x | (∅ : Finset (List ℕ)) = S}) by
    ext x
    change ((if h : (aliveSet x).Finite then h.toFinset else ∅) = S) ↔ _
    by_cases h : (aliveSet x).Finite
    · rw [dite_eq_left h]
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, h,
        not_true_eq_false, false_and, or_false]
      rw [← Finset.coe_inj, h.coe_toFinset]
    · have hs : aliveSet x ≠ (↑S : Set (List ℕ)) := fun he => h (he ▸ S.finite_toSet)
      simp [h, hs]]
  exact (heq S).union (hfinite.compl.inter (by
    by_cases h : (∅ : Finset (List ℕ)) = S <;> simp [h]))

private theorem measurable_population :
    Measurable fun x : ℝ × BranchingNoise => population x.1 x.2 := by
  apply measurable_to_countable'
  intro n
  rw [show (fun x : ℝ × BranchingNoise => population x.1 x.2) ⁻¹' {n} =
      ⋃ S : {S : Finset (List ℕ) // S.card = n}, {x | extant x.1 x.2 = S.1} by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨⟨extant x.1 x.2, h⟩, rfl⟩, ?_⟩
    rintro ⟨S, h⟩
    exact (congrArg Finset.card h).trans S.2]
  exact MeasurableSet.iUnion fun S => measurableSet_extant_eq S.1

private theorem measurable_population_at (t : ℝ) : Measurable (population t) :=
  measurable_population.comp (measurable_const.prodMk measurable_id)

private theorem length_ancestralEvents (u : BranchingNoise) (a : List ℕ) :
    (ancestralEvents u a).length = a.length := by
  induction a with
  | nil => rfl
  | cons i a ih => simp [ancestralEvents, ih]

private theorem measurable_ancestral_coordinate (a : List ℕ) (i : ℕ) (hi : i < a.length) :
    Measurable fun u : BranchingNoise => (ancestralEvents u a)[i]'(by
      rwa [length_ancestralEvents]) := by
  induction a with
  | nil => simp at hi
  | cons k a ih =>
    by_cases h : i < a.length
    · have he : (fun u : BranchingNoise => (ancestralEvents u (k :: a))[i]'(by
          rwa [length_ancestralEvents])) =
          fun u : BranchingNoise => (ancestralEvents u a)[i]'(by rwa [length_ancestralEvents]) := by
        funext u
        exact List.getElem_append_left (by rwa [length_ancestralEvents])
      rw [he]
      exact ih h
    · have he : (fun u : BranchingNoise => (ancestralEvents u (k :: a))[i]'(by
          rwa [length_ancestralEvents])) =
          fun u : BranchingNoise => (birthTime u a + (u a).1, (u a).2) := by
        funext u
        simp only [ancestralEvents]
        rw [List.getElem_append_right (by rw [length_ancestralEvents]; omega)]
        have hz : i - (ancestralEvents u a).length = 0 := by
          rw [length_ancestralEvents]
          simp only [List.length_cons] at hi
          omega
        simp [hz]
      rw [he]
      exact ((measurable_birthTime a).add (measurable_pi_apply a).fst).prodMk
        (measurable_pi_apply a).snd

private theorem measurable_vertexLineage (a : List ℕ) :
    Measurable fun u => vertexLineage u a := by
  have he : (fun u => vertexLineage u a) =
      fun u : BranchingNoise => (⟨a.length, fun i =>
        (ancestralEvents u a)[i.val]'(by
          rw [length_ancestralEvents]
          exact i.isLt)⟩ : Lineage) := by
    funext u
    let l := ancestralEvents u a
    have hl : l.length = a.length := length_ancestralEvents u a
    change (⟨l.length, l.get⟩ : Lineage) =
      ⟨a.length, fun i => l.get ⟨i.val, by rw [hl]; exact i.isLt⟩⟩
    generalize a.length = n at hl ⊢
    subst n
    rfl
  rw [he]
  intro s hs
  have hs' : MeasurableSet (Sigma.mk a.length ⁻¹' s) :=
    MeasurableSpace.measurableSet_iInf.mp hs a.length
  exact (Measurable.of_eval fun i : Fin a.length =>
    measurable_ancestral_coordinate a i i.isLt) hs'

private theorem measurable_uniformLineageLaw (T : ℝ) : Measurable (uniformLineageLaw T) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  intro v hv
  let f (S : Finset (List ℕ)) (u : BranchingNoise) :=
    (S.card : ℝ≥0∞)⁻¹ * ∑ a ∈ S, s.indicator 1 (vertexLineage u a)
  have hf (S : Finset (List ℕ)) : Measurable (f S) :=
    measurable_const.mul (Finset.measurable_sum _ fun a _ =>
      (measurable_one.indicator hs).comp (measurable_vertexLineage a))
  rw [show (fun u => uniformLineageLaw T u s) ⁻¹' v =
      ⋃ S : Finset (List ℕ), {u | extant T u = S} ∩ f S ⁻¹' v by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have he : uniformLineageLaw T u s = f (extant T u) u := by
      simp [uniformLineageLaw, f, population, Measure.dirac_apply' _ hs]
    rw [he]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨S, h, hv'⟩ => h.symm ▸ hv'⟩]
  exact MeasurableSet.iUnion fun S =>
    ((measurableSet_extant_eq S).preimage (measurable_const.prodMk measurable_id)).inter (hf S hv)

private theorem measurePreserving_lifetime (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) (a : List ℕ) :
    MeasurePreserving (fun u => (u a).1) (noiseLaw r p) (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  have hfst : MeasurePreserving Prod.fst ((expMeasure r).prod p) (expMeasure r) :=
    ⟨measurable_fst, by simp [Measure.map_fst_prod]⟩
  exact hfst.comp (measurePreserving_eval_infinitePi (fun _ : List ℕ => (expMeasure r).prod p) a)

private theorem isProbabilityMeasure_noiseLaw (r : ℝ) (p : Measure ℕ)
    [IsProbabilityMeasure p] (hr : 0 < r) : IsProbabilityMeasure (noiseLaw r p) := by
  have := isProbabilityMeasure_expMeasure hr
  unfold noiseLaw
  infer_instance

private theorem expMeasure_Iic (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    expMeasure r (Set.Iic t) = ENNReal.ofReal (1 - Real.exp (-(r * t))) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := cdf_expMeasure_eq_lintegral hr t
  rw [cdf_eq_real, lintegral_exponentialPDF_eq_antiDeriv hr, ite_eq_left ht] at h
  have he := congrArg ENNReal.ofReal h
  rwa [ofReal_measureReal (measure_ne_top _ _), ENNReal.ofReal_toReal ENNReal.ofReal_ne_top] at he

private theorem lifetime_tail (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (T : ℝ) (hr : 0 < r) (hT : 0 ≤ T) (a : List ℕ) :
    (noiseLaw r p).real {u | T < (u a).1} = Real.exp (-(r * T)) := by
  have := isProbabilityMeasure_expMeasure hr
  have hm := measurePreserving_lifetime r p hr a
  change (noiseLaw r p).real ((fun u => (u a).1) ⁻¹' Set.Ioi T) = _
  rw [← map_measureReal_apply hm.measurable measurableSet_Ioi, hm.map_eq,
    ← Set.compl_Iic, measureReal_compl measurableSet_Iic]
  have hexp : Real.exp (-(r * T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hT))
  rw [probReal_univ, measureReal_def, expMeasure_Iic r T hr hT,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hexp)]
  ring

private theorem ae_lifetime_pos (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p] (hr : 0 < r) :
    ∀ᵐ u ∂noiseLaw r p, ∀ a, 0 < (u a).1 := by
  rw [ae_all_iff]
  intro a
  have hm := measurePreserving_lifetime r p hr a
  rw [ae_iff]
  rw [show {u : BranchingNoise | ¬0 < (u a).1} =
      (fun u : BranchingNoise => (u a).1) ⁻¹' Set.Iic 0 by
    ext u
    exact not_lt]
  rw [← Measure.map_apply hm.measurable measurableSet_Iic, hm.map_eq,
    expMeasure_Iic r 0 hr le_rfl]
  simp

private theorem birthTime_cons_ge_root (u : BranchingNoise) (hu : ∀ a, 0 < (u a).1)
    (i : ℕ) (a : List ℕ) : (u []).1 ≤ birthTime u (i :: a) := by
  induction a generalizing i with
  | nil => simp [birthTime]
  | cons k a ih =>
    exact (ih k).trans (le_add_of_nonneg_right (hu (k :: a)).le)

private theorem extant_eq_singleton_of_root_alive {u : BranchingNoise} {T : ℝ}
    (hu : ∀ a, 0 < (u a).1) (hT : 0 ≤ T) (hroot : T < (u []).1) :
    extant T u = {[]} := by
  classical
  have h : aliveSet (T, u) = {[]} := by
    ext a
    cases a with
    | nil => simp [aliveSet, birthTime, isVertex, hT, hroot]
    | cons i a =>
      have hn := not_le.mpr (hroot.trans_le (birthTime_cons_ge_root u hu i a))
      simp [aliveSet, hn]
  have hfinite : (aliveSet (T, u)).Finite := h ▸ Set.finite_singleton _
  change (if h : (aliveSet (T, u)).Finite then h.toFinset else ∅) = {[]}
  rw [dite_eq_left hfinite]
  ext a
  simpa only [Set.Finite.mem_toFinset, Finset.mem_singleton, Set.mem_singleton_iff] using
    Set.ext_iff.mp h a

private theorem population_eq_one_of_root_alive {u : BranchingNoise} {T : ℝ}
    (hu : ∀ a, 0 < (u a).1) (hT : 0 ≤ T) (hroot : T < (u []).1) :
    population T u = 1 := by
  rw [population, extant_eq_singleton_of_root_alive hu hT hroot]
  exact Finset.card_singleton _

private theorem survival_real_eq (r : ℝ) (p : Measure ℕ) (T : ℝ)
    [IsProbabilityMeasure (noiseLaw r p)] :
    (noiseLaw r p).real {u | 1 ≤ population T u} =
      1 - MathlibExt.Probability.pgf (population T) (noiseLaw r p) 0 := by
  rw [MathlibExt.Probability.pgf_zero _ _ (measurable_population_at T)]
  rw [show {u | 1 ≤ population T u} = {u | population T u = 0}ᶜ by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega]
  have hm : MeasurableSet {u | population T u = 0} :=
    (measurable_population_at T) (measurableSet_singleton 0)
  rw [measureReal_compl hm, probReal_univ]

private theorem pop_one_lower_bound (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (T : ℝ) (hr : 0 < r) (hT : 0 ≤ T) :
    Real.exp (-(r * T)) ≤ (noiseLaw r p).real {u | population T u = 1} := by
  have := isProbabilityMeasure_noiseLaw r p hr
  have hle : (noiseLaw r p) {u | T < (u []).1} ≤ (noiseLaw r p) {u | population T u = 1} := by
    apply measure_mono_ae
    filter_upwards [ae_lifetime_pos r p hr] with u hu hroot
    exact population_eq_one_of_root_alive hu hT hroot
  have hreal := ENNReal.toReal_mono (measure_ne_top (noiseLaw r p) _) hle
  change (noiseLaw r p).real {u | T < (u []).1} ≤ _ at hreal
  rw [lifetime_tail r p T hr hT []] at hreal
  exact hreal

private theorem uniformLineageLaw_univ (T : ℝ) (u : BranchingNoise)
    (hu : 1 ≤ population T u) : uniformLineageLaw T u Set.univ = 1 := by
  have hp : (population T u : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : population T u ≠ 0)
  simp only [uniformLineageLaw, smul_apply, sum_apply, Measure.dirac_apply_of_mem,
    Set.mem_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  change (population T u : ℝ≥0∞)⁻¹ * (population T u : ℝ≥0∞) = 1
  exact ENNReal.inv_mul_cancel hp (ENNReal.natCast_ne_top _)

private theorem isProbabilityMeasure_conditioned_uniform (r : ℝ) (p : Measure ℕ)
    [IsProbabilityMeasure (noiseLaw r p)] (T : ℝ)
    (hsurv : 0 < (noiseLaw r p).real {u | 1 ≤ population T u}) :
    IsProbabilityMeasure ((cond (noiseLaw r p) {u | 1 ≤ population T u}).bind
      (uniformLineageLaw T)) := by
  let A := {u | 1 ≤ population T u}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_population_at T)
  have : IsProbabilityMeasure (cond (noiseLaw r p) A) :=
    cond_isProbabilityMeasure_of_finite (by
      intro hz
      exact hsurv.ne' (by simp [A, measureReal_def, hz])) (measure_ne_top _ _)
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_uniformLineageLaw T).aemeasurable]
  calc
    _ = ∫⁻ _u, 1 ∂(cond (noiseLaw r p) A) := by
      apply lintegral_congr_ae
      filter_upwards [ae_cond_mem hA] with u hu
      exact uniformLineageLaw_univ T u hu
    _ = 1 := by simp

private theorem ancestralEvents_pos {u : BranchingNoise} {a : List ℕ} (ha : isVertex u a) :
    ∀ e ∈ ancestralEvents u a, 0 < e.2 := by
  induction a with
  | nil => simp [ancestralEvents]
  | cons i a ih =>
    intro e he
    rw [ancestralEvents, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih ha.1 e he
    · exact (Nat.zero_le i).trans_lt ha.2

private theorem isVertex_of_mem_extant {T : ℝ} {u : BranchingNoise} {a : List ℕ}
    (ha : a ∈ extant T u) : isVertex u a := by
  classical
  change a ∈ (if h : (aliveSet (T, u)).Finite then h.toFinset else ∅) at ha
  by_cases h : (aliveSet (T, u)).Finite
  · rw [dite_eq_left h, Set.Finite.mem_toFinset] at ha
    exact ha.1
  · simp [h] at ha

private theorem conditioned_uniform_no_zero_mark (r : ℝ) (p : Measure ℕ) (T : ℝ) :
    ((cond (noiseLaw r p) {u | 1 ≤ population T u}).bind (uniformLineageLaw T))
      {h | ∃ i : Fin h.1, (h.2 i).2 = 0} = 0 := by
  let B : Set Lineage := {h | ∃ i : Fin h.1, (h.2 i).2 = 0}
  have hB : MeasurableSet B := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet {x : Fin j → ReproductionEvent | ∃ i, (x i).2 = 0}
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => (measurable_pi_apply i).snd (measurableSet_singleton 0)
  change (_ : Measure Lineage) B = 0
  rw [Measure.bind_apply hB (measurable_uniformLineageLaw T).aemeasurable]
  have hzero (u : BranchingNoise) (a : List ℕ) (ha : a ∈ extant T u) :
      vertexLineage u a ∉ B := by
    rintro ⟨i, hi⟩
    have h := ancestralEvents_pos (isVertex_of_mem_extant ha) _ (List.get_mem _ i)
    exact h.ne' hi
  have hval (u : BranchingNoise) : uniformLineageLaw T u B = 0 := by
    simp only [uniformLineageLaw, smul_apply, sum_apply, Measure.dirac_apply' _ hB,
      smul_eq_mul]
    rw [Finset.sum_eq_zero fun a ha => Set.indicator_of_notMem (hzero u a ha) _]
    exact mul_zero _
  simp [hval]

private theorem mul_pow_sub_one_le {b : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) (n : ℕ) :
    (n : ℝ) * b ^ (n - 1) ≤ (1 - b)⁻¹ := by
  calc
    _ = ∑ _i ∈ Finset.range n, b ^ (n - 1) := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range n, b ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_of_le_one hb hb₁.le (by have := Finset.mem_range.mp hi; omega)
    _ ≤ ∑' i : ℕ, b ^ i :=
      (summable_geometric_of_lt_one hb hb₁).sum_le_tsum _ fun i _ => pow_nonneg hb i
    _ = _ := tsum_geometric_of_lt_one hb hb₁

private theorem pgf_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    Integrable (fun u => (X u : ℝ) * s ^ (X u - 1)) μ ∧
    HasDerivAt (MathlibExt.Probability.pgf X μ)
      (∫ u, (X u : ℝ) * s ^ (X u - 1) ∂μ) s := by
  let b := (s + 1) / 2
  have hsb : s < b := by dsimp [b]; linarith [hs.2]
  have hb : 0 ≤ b := hs.1.le.trans hsb.le
  have hb₁ : b < 1 := by dsimp [b]; linarith [hs.2]
  have hp (x : ℝ) : Measurable (fun u => x ^ X u) :=
    (measurable_from_nat (f := fun k => x ^ k)).comp hX
  have hd (x : ℝ) : Measurable (fun u => (X u : ℝ) * x ^ (X u - 1)) :=
    (measurable_from_nat (f := fun k => (k : ℝ) * x ^ (k - 1))).comp hX
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x u => x ^ X u) (F' := fun x u => (X u : ℝ) * x ^ (X u - 1))
    (bound := fun _ => (1 - b)⁻¹) (Ioo_mem_nhds hs.1 hsb)
    (Filter.Eventually.of_forall fun x => (hp x).aestronglyMeasurable)
    (MathlibExt.Probability.integrable_pow_of_abs_le_one hX (by
      rw [abs_of_pos hs.1]
      exact hs.2.le))
    (hd s).aestronglyMeasurable ?_ (integrable_const _)
    (ae_of_all _ fun u x _ => hasDerivAt_pow (X u) x)
  refine ae_of_all _ fun u x hx => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _))]
  calc
    (X u : ℝ) * x ^ (X u - 1) ≤ (X u : ℝ) * b ^ (X u - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le _) (Nat.cast_nonneg _)
    _ ≤ (1 - b)⁻¹ := mul_pow_sub_one_le hb hb₁ (X u)

private theorem pgf_deriv_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : Measurable X)
    (hp : 0 < μ.real {u | X u = 1}) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    DifferentiableAt ℝ (MathlibExt.Probability.pgf X μ) s ∧
    0 < deriv (MathlibExt.Probability.pgf X μ) s := by
  obtain ⟨hint, hderiv⟩ := pgf_hasDerivAt (μ := μ) hX hs
  refine ⟨hderiv.differentiableAt, ?_⟩
  rw [hderiv.deriv]
  let A := {u | X u = 1}
  have hA : MeasurableSet A := hX (measurableSet_singleton 1)
  have hi : Integrable (A.indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator hA
  have hle : A.indicator (fun _ => (1 : ℝ)) ≤ fun u => (X u : ℝ) * s ^ (X u - 1) := by
    intro u
    by_cases hu : u ∈ A
    · change X u = 1 at hu
      simp [A, hu]
    · rw [Set.indicator_of_notMem hu]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _)
  refine hp.trans_le ?_
  rw [← integral_indicator_one hA]
  exact integral_mono hi hint hle

private theorem lintegral_pow_deriv (n : ℕ) :
    (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((n : ℝ) * s ^ (n - 1))) =
      if n = 0 then 0 else 1 := by
  have hc : Continuous (fun s : ℝ => (n : ℝ) * s ^ (n - 1)) := by fun_prop
  have hi := hc.intervalIntegrable (μ := volume) 0 1
  have hderiv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_pow n x) hi
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hderiv
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hi.1.mono_set Set.Ioo_subset_Ioc_self) (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _)), hderiv]
  cases n <;> simp

private theorem isProbabilityMeasure_pgf_mixing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : Measurable X) (T : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : F T = MathlibExt.Probability.pgf X μ) (hpos : 0 < 1 - F T 0) :
    IsProbabilityMeasure (mixingLaw F T) := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  let A : Set Ω := {u | X u = 0}ᶜ
  let d := 1 - F T 0
  have hA : MeasurableSet A := (hX (measurableSet_singleton 0)).compl
  have hd : μ A = ENNReal.ofReal d := by
    rw [← ofReal_measureReal (measure_ne_top μ A)]
    congr 1
    have hm : MeasurableSet {u | X u = 0} := hX (measurableSet_singleton 0)
    change μ.real {u | X u = 0}ᶜ = 1 - F T 0
    rw [measureReal_compl hm, probReal_univ, hF,
      MathlibExt.Probability.pgf_zero X μ hX]
  have hm : Measurable (fun z : ℝ × Ω => ENNReal.ofReal ((X z.2 : ℝ) *
      z.1 ^ (X z.2 - 1))) := by
    have hx := hX.comp (measurable_snd : Measurable (Prod.snd : ℝ × Ω → Ω))
    have hk : Measurable (fun z : ℝ × Ω => X z.2 - 1) :=
      (measurable_from_nat (f := fun n : ℕ => n - 1)).comp hx
    have hcast : Measurable (fun z : ℝ × Ω => (X z.2 : ℝ)) :=
      (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hx
    exact (hcast.mul (measurable_fst.pow hk)).ennreal_ofReal
  have hmass : (∫⁻ s, ENNReal.ofReal (deriv (F T) s) ∂ν) = μ A := by
    calc
      _ = ∫⁻ s, ∫⁻ u, ENNReal.ofReal ((X u : ℝ) * s ^ (X u - 1)) ∂μ ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
        obtain ⟨hint, hderiv⟩ := pgf_hasDerivAt (μ := μ) hX hs
        rw [hF, hderiv.deriv]
        exact ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u =>
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _))
      _ = ∫⁻ u, ∫⁻ s, ENNReal.ofReal ((X u : ℝ) * s ^ (X u - 1)) ∂ν ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
      _ = μ A := by
        rw [← lintegral_indicator_one hA]
        apply lintegral_congr fun u => ?_
        change (∫⁻ s in Set.Ioo (0 : ℝ) 1, _) = _
        rw [lintegral_pow_deriv]
        by_cases hu : X u = 0 <;> simp [A, hu]
  constructor
  rw [mixingLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ s, ENNReal.ofReal (deriv (F T) s / d) ∂ν) = 1
  have he (s : ℝ) : ENNReal.ofReal (deriv (F T) s / d) =
      (ENNReal.ofReal d)⁻¹ * ENNReal.ofReal (deriv (F T) s) :=
    (ENNReal.ofReal_div_of_pos hpos).trans ENNReal.div_eq_inv_mul
  simp_rw [he]
  have hn : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hn), hmass, hd]
  exact ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top

private theorem measurable_population_pgf (P : Measure BranchingNoise) [IsFiniteMeasure P] :
    Measurable (fun x : ℝ × ℝ => MathlibExt.Probability.pgf (population x.1) P x.2) := by
  have hm : Measurable (fun x : (ℝ × ℝ) × BranchingNoise =>
      x.1.2 ^ population x.1.1 x.2) :=
    (measurable_snd.comp measurable_fst).pow
      (measurable_population.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

private theorem population_pgf_le (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) {t T s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Ioo 0 1) :
    MathlibExt.Probability.pgf (population t) (noiseLaw r p) s ≤
      1 - (1 - s) * Real.exp (-(r * T)) := by
  have := isProbabilityMeasure_noiseLaw r p hr
  let A : Set BranchingNoise := {u | population t u = 1}
  have hA : MeasurableSet A := (measurable_population_at t) (measurableSet_singleton 1)
  have hi : Integrable (A.indicator (fun _ => (1 : ℝ))) (noiseLaw r p) :=
    (integrable_const 1).indicator hA
  have hle : (fun u => s ^ population t u) ≤
      fun u => 1 - (1 - s) * A.indicator 1 u := by
    intro u
    by_cases hu : u ∈ A
    · change population t u = 1 at hu
      simp [A, hu]
    · change s ^ population t u ≤ 1 - (1 - s) * A.indicator 1 u
      rw [Set.indicator_of_notMem hu, mul_zero, sub_zero]
      exact pow_le_one₀ hs.1.le hs.2.le
  calc
    _ ≤ ∫ u, 1 - (1 - s) * A.indicator 1 u ∂noiseLaw r p :=
      integral_mono (MathlibExt.Probability.integrable_pow_of_abs_le_one
        (measurable_population_at t) (by simpa only [abs_of_pos hs.1] using hs.2.le))
        ((integrable_const 1).sub (hi.const_mul _)) hle
    _ = 1 - (1 - s) * (noiseLaw r p).real A := by
      change (∫ u, 1 - (1 - s) * A.indicator (fun _ => (1 : ℝ)) u ∂noiseLaw r p) = _
      have hind : (∫ u, A.indicator (fun _ => (1 : ℝ)) u ∂noiseLaw r p) =
          (noiseLaw r p).real A := integral_indicator_one hA
      rw [integral_sub (integrable_const 1) (hi.const_mul _), integral_const_mul, hind]
      simp
    _ ≤ _ := by
      apply sub_le_sub_left
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2.le)
      exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2 hr.le))).trans
        (pop_one_lower_bound r p t hr ht.1)

private theorem measurable_markedDensity (r : ℝ) (p : Measure ℕ) (T : ℝ)
    [IsFiniteMeasure (noiseLaw r p)] :
    Measurable (fun x : ℝ × ReproductionEvent => ENNReal.ofReal
      (lineageIntensity r p (fun t => MathlibExt.Probability.pgf (population t) (noiseLaw r p))
        T x.1 x.2.1 x.2.2)) := by
  have hk : Measurable (fun x : ℝ × ReproductionEvent => x.2.2) :=
    measurable_snd.comp measurable_snd
  have hc : Measurable (fun k : ℕ => r * k * p.real {k}) := measurable_from_nat
  have hn : Measurable (fun k : ℕ => k - 1) := measurable_from_nat
  have ht : Measurable (fun x : ℝ × ReproductionEvent => T - x.2.1) :=
    measurable_const.sub (measurable_fst.comp measurable_snd)
  have hf := (measurable_population_pgf (noiseLaw r p)).comp (ht.prodMk measurable_fst)
  exact ((hc.comp hk).mul (hf.pow (hn.comp hk))).ennreal_ofReal

private theorem isFiniteMeasure_markedIntensity (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (T : ℝ) (hr : 0 < r) (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    IsFiniteMeasure (markedIntensity r p
      (fun t => MathlibExt.Probability.pgf (population t) (noiseLaw r p)) T s) := by
  have := isProbabilityMeasure_noiseLaw r p hr
  let b := 1 - (1 - s) * Real.exp (-(r * T))
  have hb : 0 ≤ b := by
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hT))
    have h := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hs.2.le)
    dsimp [b]
    linarith [hs.1]
  have hb₁ : b < 1 := sub_lt_self _ (mul_pos (sub_pos.mpr hs.2) (Real.exp_pos _))
  let C := ENNReal.ofReal (r * (1 - b)⁻¹)
  let F := fun t => MathlibExt.Probability.pgf (population t) (noiseLaw r p)
  let m := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  have hmass : (∑' k : ℕ, p {k}) = 1 := by
    simpa using (lintegral_countable' (fun _ : ℕ => (1 : ℝ≥0∞)) (μ := p)).symm
  have hbound {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (k : ℕ) :
      ENNReal.ofReal (lineageIntensity r p F T s t k) ≤ C * p {k} := by
    have hF₀ : 0 ≤ F (T - t) s :=
      integral_nonneg fun _ => pow_nonneg hs.1.le _
    have hF : F (T - t) s ≤ b :=
      population_pgf_le r p hr ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1.le⟩ hs
    dsimp only [C]
    rw [← ofReal_measureReal (measure_ne_top p {k}),
      ← ENNReal.ofReal_mul (mul_nonneg hr.le (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)))]
    apply ENNReal.ofReal_le_ofReal
    unfold lineageIntensity
    calc
      _ = r * ((k : ℝ) * F (T - t) s ^ (k - 1)) * p.real {k} := by ring
      _ ≤ r * ((k : ℝ) * b ^ (k - 1)) * p.real {k} :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF₀ hF _) (Nat.cast_nonneg _)) hr.le)
          measureReal_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_pow_sub_one_le hb hb₁ k) hr.le) measureReal_nonneg
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (b := C * ENNReal.ofReal (T - 0)) (by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  apply (lintegral_prod_le _).trans
  simp_rw [lintegral_count]
  calc
    _ ≤ ∫⁻ _t, C ∂m := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      calc
        _ ≤ ∑' k : ℕ, C * p {k} := tsum_le_tsum (hbound ht)
        _ = C := by rw [ENNReal.tsum_mul_left, hmass, mul_one]
    _ = _ := by simp [m, Real.volume_Ioo]

private theorem measurable_pi_measures {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    (ν : S → Measure E) (hν : Measurable ν) (hfin : ∀ x, IsFiniteMeasure (ν x)) (n : ℕ) :
    Measurable (fun x => Measure.pi fun _ : Fin n => ν x) := by
  classical
  let C := Set.univ.pi '' Set.univ.pi (fun _ : Fin n => {s : Set E | MeasurableSet s})
  have hC : IsPiSystem C := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ _
    refine ⟨fun i => U i ∩ V i, ?_, ?_⟩
    · exact Set.mem_univ_pi.mpr fun i =>
        (Set.mem_univ_pi.mp hU i).inter (Set.mem_univ_pi.mp hV i)
    · ext z
      simp only [Set.mem_univ_pi, Set.mem_inter_iff]
      exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  let L (x : S) := Measure.pi fun _ : Fin n => ν x
  have hL (x : S) : IsFiniteMeasure (L x) := by
    have := hfin x
    dsimp [L]
    infer_instance
  have hU : Measurable (fun x => L x Set.univ) := by
    have he (x : S) : L x Set.univ = ∏ _i : Fin n, ν x Set.univ := by
      have := hfin x
      exact Measure.pi_univ _
    simp_rw [he]
    exact Finset.measurable_prod _ fun _ _ => (Measure.measurable_coe MeasurableSet.univ).comp hν
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter (C := fun A _ => Measurable (fun x => L x A))
    generateFrom_pi.symm hC ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨U, hU, rfl⟩
    have hm (i : Fin n) : MeasurableSet (U i) := Set.mem_univ_pi.mp hU i
    have he (x : S) : L x (Set.univ.pi U) = ∏ i, ν x (U i) := by
      have := hfin x
      exact Measure.pi_pi _ _
    simp_rw [he]
    exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hm i)).comp hν
  · intro A hA h
    have he (x : S) : L x Aᶜ = L x Set.univ - L x A := by
      have := hL x
      exact measure_compl hA (measure_ne_top _ _)
    simp_rw [he]
    exact hU.sub h
  · intro f hd hf h
    simp_rw [measure_iUnion hd hf]
    exact Measurable.tsum h

private noncomputable def lineagePoissonKernel (r : ℝ) (p : Measure ℕ) (T : ℝ) (s : ℝ) :
    Measure ReproductionEvent := by
  classical
  exact if s ∈ Set.Ioo 0 1 then markedIntensity r p
    (fun t => MathlibExt.Probability.pgf (population t) (noiseLaw r p)) T s else 0

private theorem measurable_lineagePoissonKernel (r : ℝ) (p : Measure ℕ) (T : ℝ)
    [IsFiniteMeasure (noiseLaw r p)] : Measurable (lineagePoissonKernel r p T) := by
  classical
  have hm : Measurable (markedIntensity r p
      (fun t => MathlibExt.Probability.pgf (population t) (noiseLaw r p)) T) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [markedIntensity, withDensity_apply _ hA]
    exact (measurable_markedDensity r p T).lintegral_prod_right'
  exact hm.piecewise measurableSet_Ioo measurable_const

private theorem isFiniteMeasure_lineagePoissonKernel (r : ℝ) (p : Measure ℕ)
    [IsProbabilityMeasure p] (T : ℝ) (hr : 0 < r) (hT : 0 ≤ T) (s : ℝ) :
    IsFiniteMeasure (lineagePoissonKernel r p T s) := by
  classical
  by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
  · simpa only [lineagePoissonKernel, ite_eq_left hs] using
      isFiniteMeasure_markedIntensity r p T hr hT hs
  · simp only [lineagePoissonKernel, ite_eq_right hs]
    infer_instance

open MathlibExt.Probability.PoissonPointProcess in
private theorem measurable_poissonPointProcess {S E : Type*}
    [MeasurableSpace S] [MeasurableSpace E] (μ : S → Measure E)
    (hμ : Measurable μ) (hf : ∀ x, IsFiniteMeasure (μ x)) :
    Measurable (fun x => @poissonPointProcess _ _ (μ x) (hf x)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [poissonPointProcess, Measure.sum_apply _ hA, smul_apply, smul_eq_mul]
  refine Measurable.tsum fun n => ?_
  have hmass : Measurable (fun x => (μ x).real Set.univ) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hμ).ennreal_toReal
  exact ((hmass.neg.exp.div_const _).ennreal_ofReal).mul
    ((Measure.measurable_coe hA).comp ((Measure.measurable_map _
      (measurable_countingMeasure n)).comp (measurable_pi_measures μ hμ hf n)))

private theorem root_alive_of_mem_extant {T : ℝ} {u : BranchingNoise}
    (ha : [] ∈ extant T u) : T < (u []).1 := by
  classical
  change [] ∈ (if h : (aliveSet (T, u)).Finite then h.toFinset else ∅) at ha
  by_cases h : (aliveSet (T, u)).Finite
  · rw [dite_eq_left h, Set.Finite.mem_toFinset] at ha
    simpa [birthTime] using ha.2.2
  · simp [h] at ha

private theorem measurable_eventAt (i : ℕ) : Measurable fun h : Lineage => eventAt h i := by
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  by_cases hi : i < n
  · change MeasurableSet ((fun e : Fin n → ReproductionEvent =>
        if hi : i < n then e ⟨i, hi⟩ else (0, 0)) ⁻¹' A)
    simp only [dite_eq_left hi]
    exact measurable_pi_apply (⟨i, hi⟩ : Fin n) hA
  · change MeasurableSet ((fun e : Fin n → ReproductionEvent =>
        if hi : i < n then e ⟨i, hi⟩ else (0, 0)) ⁻¹' A)
    simp only [dite_eq_right hi]
    exact measurable_const hA

private theorem measurableSet_markSequence (j : ℕ) (sizes : Fin j → ℕ) :
    MeasurableSet {h : Lineage | h.1 = j ∧ ∀ i : Fin j, (eventAt h i.val).2 = sizes i} := by
  have hj : Measurable (fun h : Lineage => h.1) := by
    intro A hA
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((fun _ : Fin n → ReproductionEvent => n) ⁻¹' A)
    exact measurable_const hA
  have hmarks : MeasurableSet {h : Lineage | ∀ i : Fin j, (eventAt h i.val).2 = sizes i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_eventAt i.val).snd (measurableSet_singleton _)
  exact (hj (measurableSet_singleton j)).inter hmarks

private theorem measurable_lineageCountingMeasure : Measurable (fun h : Lineage =>
    MathlibExt.Probability.PoissonPointProcess.countingMeasure h.2) := by
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  exact MathlibExt.Probability.PoissonPointProcess.measurable_countingMeasure j hA

private theorem lintegral_population_weight (n : ℕ) (hn : n ≠ 0) :
    (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (n - 1))) = (n : ℝ≥0∞)⁻¹ := by
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have he : (n : ℝ≥0∞) * (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (n - 1))) = 1 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    have h (s : ℝ) :
        (n : ℝ≥0∞) * ENNReal.ofReal (s ^ (n - 1)) =
          ENNReal.ofReal ((n : ℝ) * s ^ (n - 1)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    simp_rw [h, lintegral_pow_deriv, ite_eq_right hn]
  calc
    _ = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) *
        (∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ (n - 1)))) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn₀ (ENNReal.natCast_ne_top n), one_mul]
    _ = _ := by rw [he, mul_one]

private theorem conditioned_uniform_lintegral (P : Measure BranchingNoise)
    [IsProbabilityMeasure P] (T : ℝ) {B : Set Lineage} (hB : MeasurableSet B) :
    let A : Set BranchingNoise := {u | 1 ≤ population T u}
    ((cond P A).bind (uniformLineageLaw T)) B =
      (P A)⁻¹ * ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ u,
        ENNReal.ofReal (s ^ (population T u - 1)) *
          (∑ a ∈ extant T u, B.indicator 1 (vertexLineage u a)) ∂P := by
  classical
  dsimp only
  let A : Set BranchingNoise := {u | 1 ≤ population T u}
  let v (u : BranchingNoise) := uniformLineageLaw T u B
  let f (u : BranchingNoise) : ℝ≥0∞ := ∑ a ∈ extant T u, B.indicator 1 (vertexLineage u a)
  let w (s : ℝ) (u : BranchingNoise) := ENNReal.ofReal (s ^ (population T u - 1)) * f u
  have hv (u : BranchingNoise) : v u = (population T u : ℝ≥0∞)⁻¹ * f u := by
    simp [v, f, uniformLineageLaw, Measure.dirac_apply' _ hB]
  have hzero {u : BranchingNoise} (hu : population T u = 0) : f u = 0 := by
    have he : extant T u = ∅ := Finset.card_eq_zero.mp hu
    simp [f, he]
  have hf (u : BranchingNoise) : f u = (population T u : ℝ≥0∞) * v u := by
    rw [hv]
    by_cases hu : population T u = 0
    · simp [hu, hzero hu]
    · rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hu) (ENNReal.natCast_ne_top _),
        one_mul]
  have hm : Measurable v := (Measure.measurable_coe hB).comp (measurable_uniformLineageLaw T)
  have hp : Measurable fun u => population T u - 1 :=
    (measurable_from_nat (f := fun n : ℕ => n - 1)).comp (measurable_population_at T)
  have hcast : Measurable (fun u => (population T u : ℝ≥0∞)) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_population_at T)
  have hw : Measurable (Function.uncurry w) := by
    change Measurable (fun x : ℝ × BranchingNoise =>
      ENNReal.ofReal (x.1 ^ (population T x.2 - 1)) * f x.2)
    simp_rw [hf]
    exact ((measurable_fst.pow (hp.comp measurable_snd)).ennreal_ofReal).mul
      ((hcast.mul hm).comp measurable_snd)
  change ((cond P A).bind (uniformLineageLaw T)) B =
    (P A)⁻¹ * ∫⁻ s in Set.Ioo (0 : ℝ) 1, ∫⁻ u, w s u ∂P
  rw [Measure.bind_apply hB (measurable_uniformLineageLaw T).aemeasurable,
    ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [lintegral_lintegral_swap hw.aemeasurable]
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_population_at T)
  rw [← lintegral_indicator hA]
  apply lintegral_congr fun u => ?_
  by_cases hu : u ∈ A
  · rw [Set.indicator_of_mem hu]
    have hn : population T u ≠ 0 := by
      change 1 ≤ population T u at hu
      omega
    change v u = ∫⁻ s in Set.Ioo (0 : ℝ) 1, w s u
    simp only [w]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_population_weight _ hn, hv]
  · have hn : population T u = 0 := by
      change ¬1 ≤ population T u at hu
      omega
    rw [Set.indicator_of_notMem hu]
    simp [w, hzero hn]

/-! ### Splitting the genealogy at the root -/

/-- The subtree of the root's child `k`, readdressed so that the child is its root. -/
private def subtree (u : BranchingNoise) (k : ℕ) : BranchingNoise := fun b => u (b ++ [k])

/-- An event shifted forward in time by `τ`. -/
private def shiftEvent (τ : ℝ) (e : ReproductionEvent) : ReproductionEvent := (τ + e.1, e.2)

/-- Prepend an event to a lineage whose times are shifted by `τ`. -/
private def consLineage (x : ReproductionEvent) (τ : ℝ) (h : Lineage) : Lineage :=
  ⟨h.1 + 1, Fin.cons x (fun i => shiftEvent τ (h.2 i))⟩

private theorem birthTime_append (u : BranchingNoise) (k : ℕ) (b : List ℕ) :
    birthTime u (b ++ [k]) = (u []).1 + birthTime (subtree u k) b := by
  induction b with
  | nil => simp [birthTime]
  | cons i b ih =>
    simp only [List.cons_append, birthTime, ih, subtree]
    ring

private theorem isVertex_append (u : BranchingNoise) (k : ℕ) (b : List ℕ) :
    isVertex u (b ++ [k]) ↔ k < (u []).2 ∧ isVertex (subtree u k) b := by
  induction b with
  | nil => simp [isVertex]
  | cons i b ih =>
    simp only [List.cons_append, isVertex, ih, subtree]
    tauto

private theorem ancestralEvents_append (u : BranchingNoise) (k : ℕ) (b : List ℕ) :
    ancestralEvents u (b ++ [k]) =
      u [] :: (ancestralEvents (subtree u k) b).map (shiftEvent (u []).1) := by
  induction b with
  | nil => simp [ancestralEvents, birthTime]
  | cons i b ih =>
    simp only [List.cons_append, ancestralEvents, ih, List.map_append, List.map_cons,
      List.map_nil, birthTime_append, shiftEvent, subtree, add_assoc]

private theorem lineage_cons_map (x : ReproductionEvent) (f : ReproductionEvent → ReproductionEvent)
    (l : List ReproductionEvent) :
    (⟨(x :: l.map f).length, (x :: l.map f).get⟩ : Lineage) =
      ⟨l.length + 1, Fin.cons x (fun i => f (l.get i))⟩ := by
  apply Sigma.ext (by simp)
  rw [Fin.heq_fun_iff (by simp)]
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [List.get_eq_getElem, List.length_cons, Fin.val_succ, List.getElem_cons_succ,
      List.getElem_map]
    rfl

private theorem vertexLineage_append (u : BranchingNoise) (k : ℕ) (b : List ℕ) :
    vertexLineage u (b ++ [k]) = consLineage (u []) (u []).1 (vertexLineage (subtree u k) b) := by
  simp only [vertexLineage, consLineage]
  rw [ancestralEvents_append]
  exact lineage_cons_map _ _ _

private theorem mem_aliveSet_append (t : ℝ) (u : BranchingNoise) (k : ℕ) (b : List ℕ) :
    b ++ [k] ∈ aliveSet (t, u) ↔
      k < (u []).2 ∧ b ∈ aliveSet (t - (u []).1, subtree u k) := by
  simp only [aliveSet, Set.mem_ofPred_eq, isVertex_append, birthTime_append]
  change _ ↔ _ ∧ _ ∧ _ ∧ t - (u []).1 < _ + (u (b ++ [k])).1
  constructor
  · rintro ⟨⟨hk, hv⟩, h1, h2⟩
    exact ⟨hk, hv, by linarith, by linarith⟩
  · rintro ⟨hk, hv, h1, h2⟩
    exact ⟨⟨hk, hv⟩, by linarith, by linarith⟩

private theorem mem_aliveSet_nil (t : ℝ) (u : BranchingNoise) :
    [] ∈ aliveSet (t, u) ↔ 0 ≤ t ∧ t < (u []).1 := by
  simp [aliveSet, isVertex, birthTime]

private theorem mem_extant_iff {t : ℝ} {u : BranchingNoise} (h : (aliveSet (t, u)).Finite)
    {a : List ℕ} : a ∈ extant t u ↔ a ∈ aliveSet (t, u) := by
  classical
  change a ∈ (if h : (aliveSet (t, u)).Finite then h.toFinset else ∅) ↔ _
  rw [dite_eq_left h, Set.Finite.mem_toFinset]

private theorem mem_aliveSet_of_mem_extant {t : ℝ} {u : BranchingNoise} {a : List ℕ}
    (ha : a ∈ extant t u) : a ∈ aliveSet (t, u) := by
  classical
  change a ∈ (if h : (aliveSet (t, u)).Finite then h.toFinset else ∅) at ha
  by_cases h : (aliveSet (t, u)).Finite
  · rwa [dite_eq_left h, Set.Finite.mem_toFinset] at ha
  · simp [h] at ha

private theorem aliveSet_subtree_finite {t : ℝ} {u : BranchingNoise}
    (h : (aliveSet (t, u)).Finite) {k : ℕ} (hk : k < (u []).2) :
    (aliveSet (t - (u []).1, subtree u k)).Finite := by
  refine (h.preimage (f := fun b : List ℕ => b ++ [k])
    (List.append_left_injective [k]).injOn).subset fun b hb => ?_
  exact (mem_aliveSet_append t u k b).mpr ⟨hk, hb⟩

private theorem birthTime_nonneg {u : BranchingNoise} (hu : ∀ a, 0 < (u a).1) (a : List ℕ) :
    0 ≤ birthTime u a := by
  induction a with
  | nil => exact le_rfl
  | cons i a ih => exact add_nonneg ih (hu a).le

private theorem extant_decomp {t : ℝ} {u : BranchingNoise} (h : (aliveSet (t, u)).Finite) :
    extant t u = (if 0 ≤ t ∧ t < (u []).1 then {[]} else ∅) ∪
      (Finset.range (u []).2).biUnion (fun k => (extant (t - (u []).1) (subtree u k)).map
        ⟨fun b => b ++ [k], List.append_left_injective [k]⟩) := by
  classical
  ext a
  rw [mem_extant_iff h, Finset.mem_union, Finset.mem_biUnion]
  rcases List.eq_nil_or_concat' a with rfl | ⟨b, k, rfl⟩
  · rw [mem_aliveSet_nil]
    constructor
    · intro hr
      exact Or.inl (by simp [hr])
    · rintro (hr | ⟨k, _, hk⟩)
      · by_contra hn
        simp [hn] at hr
      · simp at hk
  · rw [mem_aliveSet_append]
    constructor
    · rintro ⟨hk, hb⟩
      refine Or.inr ⟨k, Finset.mem_range.mpr hk, ?_⟩
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨b, (mem_extant_iff (aliveSet_subtree_finite h hk)).mpr hb, rfl⟩
    · rintro (hr | ⟨k', hk', hb⟩)
      · split_ifs at hr <;> simp at hr
      · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hb
        obtain ⟨b', hb', he⟩ := hb
        obtain ⟨rfl, hk⟩ := List.append_inj' he rfl
        obtain rfl := List.singleton_inj.mp hk
        exact ⟨Finset.mem_range.mp hk', mem_aliveSet_of_mem_extant hb'⟩

private theorem sum_extant_decomp {M : Type*} [AddCommMonoid M] {t : ℝ} {u : BranchingNoise}
    (h : (aliveSet (t, u)).Finite) (f : List ℕ → M) :
    ∑ a ∈ extant t u, f a = (if 0 ≤ t ∧ t < (u []).1 then f [] else 0) +
      ∑ k ∈ Finset.range (u []).2, ∑ b ∈ extant (t - (u []).1) (subtree u k), f (b ++ [k]) := by
  classical
  rw [extant_decomp h, Finset.sum_union, Finset.sum_biUnion]
  · congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_map]
      rfl
  · intro k _ k' _ hkk'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ha ha'
    obtain ⟨b, _, rfl⟩ := ha
    obtain ⟨b', _, he⟩ := ha'
    exact hkk' (List.singleton_inj.mp (List.append_inj' he rfl).2).symm
  · rw [Finset.disjoint_left]
    intro a ha ha'
    split_ifs at ha
    · simp only [Finset.mem_singleton] at ha
      subst ha
      simp at ha'
    · simp at ha

private theorem population_decomp {t : ℝ} {u : BranchingNoise} (h : (aliveSet (t, u)).Finite) :
    population t u = (if 0 ≤ t ∧ t < (u []).1 then 1 else 0) +
      ∑ k ∈ Finset.range (u []).2, population (t - (u []).1) (subtree u k) := by
  have := sum_extant_decomp h (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  exact this

private theorem extant_eq_empty_of_neg {t : ℝ} {u : BranchingNoise} (hu : ∀ a, 0 < (u a).1)
    (ht : t < 0) : extant t u = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  have h := mem_aliveSet_of_mem_extant ha
  exact absurd (h.2.1.trans_lt ht) (not_lt.mpr (birthTime_nonneg hu a))

/-! ### Independence of the root and its child subtrees -/

/-- The family of generating functions `t ↦ F_t` of the population sizes. -/
private noncomputable abbrev pgfFlow (r : ℝ) (p : Measure ℕ) : ℝ → ℝ → ℝ :=
  fun t => MathlibExt.Probability.pgf (population t) (noiseLaw r p)

private theorem measurable_subtree : Measurable fun u : BranchingNoise => subtree u :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

private theorem map_subtree_noiseLaw (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) :
    (noiseLaw r p).map (fun u => subtree u) =
      Measure.infinitePi (fun _ : ℕ => noiseLaw r p) := by
  have := isProbabilityMeasure_expMeasure hr
  have hinj : Function.Injective (fun q : ℕ × List ℕ => q.2 ++ [q.1]) := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ h
    obtain ⟨rfl, hk⟩ := List.append_inj' h rfl
    obtain rfl := List.singleton_inj.mp hk
    rfl
  have he : (fun u : BranchingNoise => subtree u) =
      (MeasurableEquiv.curry ℕ (List ℕ) (ℝ × ℕ)) ∘ (fun u q => u (q.2 ++ [q.1])) := by
    funext u
    rfl
  rw [he, ← Measure.map_map (MeasurableEquiv.measurable _)
    (Measurable.of_eval (f := fun (u : BranchingNoise) (q : ℕ × List ℕ) => u (q.2 ++ [q.1]))
      fun _ => measurable_pi_apply _), noiseLaw,
    Measure.map_infinitePi_infinitePi_of_inj hinj]
  exact Measure.infinitePi_map_curry (fun _ _ => (expMeasure r).prod p)

private theorem measurePreserving_rootSplit (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) :
    MeasurePreserving (fun u : BranchingNoise => (u [], subtree u)) (noiseLaw r p)
      (((expMeasure r).prod p).prod (Measure.infinitePi fun _ : ℕ => noiseLaw r p)) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_noiseLaw r p hr
  have hind : iIndepFun (fun (a : List ℕ) (u : BranchingNoise) => u a) (noiseLaw r p) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hset := hind.indepFun_set {[]} {a | a ≠ []}
    (Set.disjoint_left.mpr fun _ ha hb => hb ha) (fun a => measurable_pi_apply a)
  have h2 : IndepFun (fun u : BranchingNoise => u []) (fun u => subtree u) (noiseLaw r p) :=
    hset.comp (φ := fun g : ({[]} : Set (List ℕ)) → ℝ × ℕ => g ⟨[], rfl⟩)
      (ψ := fun (g : {a : List ℕ | a ≠ []} → ℝ × ℕ) (k : ℕ) (b : List ℕ) =>
        g ⟨b ++ [k], by simp⟩)
      (measurable_pi_apply _)
      (Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)
  refine ⟨(measurable_pi_apply []).prodMk measurable_subtree, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply []).aemeasurable
    measurable_subtree.aemeasurable).mp h2, map_subtree_noiseLaw r p hr]
  congr
  exact (measurePreserving_eval_infinitePi _ []).map_eq

/-- A noise with prescribed root coordinates and prescribed subtree at the root's child `0`. -/
private def graft (x : ReproductionEvent) (w : BranchingNoise) : BranchingNoise :=
  fun a => if a = [] then x else w a.dropLast

private theorem measurable_graft :
    Measurable fun z : ReproductionEvent × BranchingNoise => graft z.1 z.2 := by
  refine Measurable.of_eval fun a => ?_
  by_cases ha : a = []
  · simp only [graft, ha, ite_true]
    exact measurable_fst
  · simp only [graft, ha, ite_false]
    exact (measurable_pi_apply _).comp measurable_snd

private theorem consLineage_vertexLineage (x : ReproductionEvent) (w : BranchingNoise)
    (b : List ℕ) :
    consLineage x x.1 (vertexLineage w b) = vertexLineage (graft x w) (b ++ [0]) := by
  have hs : subtree (graft x w) 0 = w := by
    funext b
    simp [subtree, graft]
  rw [vertexLineage_append, hs]
  rfl

private theorem measurable_sum_extant {α : Type*} [MeasurableSpace α] {τ : α → ℝ}
    {w : α → BranchingNoise} (hτ : Measurable τ) (hw : Measurable w)
    (f : List ℕ → α → ℝ≥0∞) (hf : ∀ b, Measurable (f b)) :
    Measurable fun x => ∑ b ∈ extant (τ x) (w x), f b x := by
  have he : (fun x => ∑ b ∈ extant (τ x) (w x), f b x) = fun x =>
      ∑' S : Finset (List ℕ),
        {x | extant (τ x) (w x) = S}.indicator (fun x => ∑ b ∈ S, f b x) x := by
    funext x
    rw [tsum_eq_single (extant (τ x) (w x)) ?_]
    · exact (Set.indicator_of_mem (f := fun y => ∑ b ∈ extant (τ x) (w x), f b y)
        (show x ∈ {x | extant (τ x) (w x) = extant (τ x) (w x)} from rfl)).symm
    · intro S hS
      exact Set.indicator_of_notMem (f := fun y => ∑ b ∈ S, f b y)
        (show x ∉ {x | extant (τ x) (w x) = S} from fun (h : extant (τ x) (w x) = S) =>
          hS h.symm)
  rw [he]
  refine Measurable.tsum fun S => (Finset.measurable_sum _ fun b _ => hf b).indicator ?_
  exact (measurableSet_extant_eq S).preimage (hτ.prodMk hw)

/-- `s^(N_t - 1)` times the number of extant vertices at depth `j` whose lineage lies in `C`. -/
private noncomputable def spineWeight (s : ℝ) (j : ℕ) (t : ℝ) (C : Set Lineage)
    (u : BranchingNoise) : ℝ≥0∞ :=
  ENNReal.ofReal (s ^ (population t u - 1)) *
    ∑ a ∈ extant t u, if a.length = j then C.indicator 1 (vertexLineage u a) else 0

private theorem measurable_spineWeight_shift (s : ℝ) (j : ℕ) (t : ℝ) {C : Set Lineage}
    (hC : MeasurableSet C) :
    Measurable fun z : ReproductionEvent × BranchingNoise =>
      spineWeight s j (t - z.1.1) (consLineage z.1 z.1.1 ⁻¹' C) z.2 := by
  have hτ : Measurable fun z : ReproductionEvent × BranchingNoise => t - z.1.1 :=
    measurable_const.sub (measurable_fst.comp measurable_fst)
  have hN : Measurable fun z : ReproductionEvent × BranchingNoise =>
      population (t - z.1.1) z.2 :=
    measurable_population.comp (hτ.prodMk measurable_snd)
  refine (((measurable_from_nat (f := fun n : ℕ => s ^ (n - 1))).comp hN).ennreal_ofReal).mul ?_
  refine measurable_sum_extant hτ measurable_snd _ fun b => ?_
  by_cases hb : b.length = j
  · simp only [hb, ite_true]
    have he : (fun z : ReproductionEvent × BranchingNoise =>
        (consLineage z.1 z.1.1 ⁻¹' C).indicator (1 : Lineage → ℝ≥0∞) (vertexLineage z.2 b)) =
        fun z => C.indicator 1 (vertexLineage (graft z.1 z.2) (b ++ [0])) := by
      funext z
      rw [← consLineage_vertexLineage]
      rfl
    rw [he]
    exact (measurable_one.indicator hC).comp ((measurable_vertexLineage _).comp measurable_graft)
  · simp only [hb, ite_false]
    exact measurable_const

private theorem measurable_spineWeight (s : ℝ) (j : ℕ) (t : ℝ) {C : Set Lineage}
    (hC : MeasurableSet C) : Measurable (spineWeight s j t C) := by
  refine (((measurable_from_nat (f := fun n : ℕ => s ^ (n - 1))).comp
    (measurable_population_at t)).ennreal_ofReal).mul ?_
  refine measurable_sum_extant measurable_const measurable_id _ fun b => ?_
  by_cases hb : b.length = j
  · simp only [hb, ite_true]
    exact (measurable_one.indicator hC).comp (measurable_vertexLineage b)
  · simp only [hb, ite_false]
    exact measurable_const

private theorem spineWeight_succ {s : ℝ} (hs : 0 ≤ s) (j : ℕ) (t : ℝ) (C : Set Lineage)
    {u : BranchingNoise} (hu : ∀ a, 0 < (u a).1) (h : (aliveSet (t, u)).Finite) :
    spineWeight s (j + 1) t C u = ∑ k ∈ Finset.range (u []).2,
      (∏ k' ∈ (Finset.range (u []).2).erase k,
        ENNReal.ofReal (s ^ population (t - (u []).1) (subtree u k'))) *
      spineWeight s j (t - (u []).1) (consLineage (u []) (u []).1 ⁻¹' C) (subtree u k) := by
  classical
  set τ := (u []).1 with hτ
  set L := (u []).2 with hL
  set C' := consLineage (u []) τ ⁻¹' C with hC'
  let S : ℕ → ℝ≥0∞ := fun k => ∑ b ∈ extant (t - τ) (subtree u k),
    if b.length = j then C'.indicator 1 (vertexLineage (subtree u k) b) else 0
  have hsum : (∑ a ∈ extant t u,
      if a.length = j + 1 then C.indicator 1 (vertexLineage u a) else 0) =
      ∑ k ∈ Finset.range L, S k := by
    rw [sum_extant_decomp h]
    have h0 : (if 0 ≤ t ∧ t < τ then
        (if ([] : List ℕ).length = j + 1 then C.indicator 1 (vertexLineage u []) else 0)
        else (0 : ℝ≥0∞)) = 0 := by
      simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff,
      vertexLineage_append]
    rfl
  unfold spineWeight
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  change ENNReal.ofReal (s ^ (population t u - 1)) * S k = _ * (_ * S k)
  by_cases hS : S k = 0
  · simp [hS]
  obtain ⟨b, hb, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have hNk : 1 ≤ population (t - τ) (subtree u k) := Finset.card_pos.mpr ⟨b, hb⟩
  have hroot : ¬(0 ≤ t ∧ t < τ) := by
    rintro ⟨-, ht⟩
    have h1 := (mem_aliveSet_of_mem_extant hb).2.1
    have h2 := birthTime_nonneg (u := subtree u k) (fun a => hu (a ++ [k])) b
    change birthTime (subtree u k) b ≤ t - τ at h1
    linarith
  have hN : population t u = ∑ k' ∈ Finset.range L, population (t - τ) (subtree u k') := by
    rw [population_decomp h, ← hτ, ← hL]
    simp [hroot]
  rw [hN, ← Finset.add_sum_erase _ _ hk]
  have he : population (t - τ) (subtree u k) +
      ∑ k' ∈ (Finset.range L).erase k, population (t - τ) (subtree u k') - 1 =
      (population (t - τ) (subtree u k) - 1) +
        ∑ k' ∈ (Finset.range L).erase k, population (t - τ) (subtree u k') := by
    omega
  rw [he, pow_add, ← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_mul (pow_nonneg hs _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hs _)]
  ring

/-! ### The spine recursion -/

private theorem aliveSet_finite_of_bornBy {t : ℝ} {u : BranchingNoise}
    (h : (bornBy t u).Finite) : (aliveSet (t, u)).Finite :=
  h.subset fun _ ha => ⟨ha.1, ha.2.1⟩

private theorem pgfFlow_nonneg (r : ℝ) (p : Measure ℕ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ pgfFlow r p t s :=
  integral_nonneg fun _ => pow_nonneg hs _

private theorem lintegral_pgf_pow (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p] (hr : 0 < r)
    (t : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    ∫⁻ w, ENNReal.ofReal (s ^ population t w) ∂noiseLaw r p =
      ENNReal.ofReal (pgfFlow r p t s) := by
  have := isProbabilityMeasure_noiseLaw r p hr
  refine (ofReal_integral_eq_lintegral_ofReal
    (MathlibExt.Probability.integrable_pow_of_abs_le_one (measurable_population_at t) ?_)
    (ae_of_all _ fun _ => pow_nonneg hs.1.le _)).symm
  rw [abs_of_pos hs.1]
  exact hs.2.le

/-- The root-split form of `spineWeight` at depth `j + 1`. -/
private noncomputable def spineSum (φ : ℝ → BranchingNoise → ℝ≥0∞)
    (W : ReproductionEvent → BranchingNoise → ℝ≥0∞) (x : ReproductionEvent)
    (v : ℕ → BranchingNoise) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range x.2, (∏ k' ∈ (Finset.range x.2).erase k, φ x.1 (v k')) * W x (v k)

private theorem measurable_spineSum {φ : ℝ → BranchingNoise → ℝ≥0∞}
    {W : ReproductionEvent → BranchingNoise → ℝ≥0∞}
    (hφ : Measurable fun z : ℝ × BranchingNoise => φ z.1 z.2)
    (hW : Measurable fun z : ReproductionEvent × BranchingNoise => W z.1 z.2) :
    Measurable fun z : ReproductionEvent × (ℕ → BranchingNoise) => spineSum φ W z.1 z.2 := by
  have hG (L : ℕ) : Measurable fun q : ℝ × (ℕ → BranchingNoise) => spineSum φ W (q.1, L) q.2 := by
    have hprod (k : ℕ) : Measurable fun q : ℝ × (ℕ → BranchingNoise) =>
        ∏ k' ∈ (Finset.range L).erase k, φ q.1 (q.2 k') :=
      Finset.measurable_prod _ fun k' _ =>
        hφ.comp (measurable_fst.prodMk ((measurable_pi_apply k').comp measurable_snd))
    have hw (k : ℕ) : Measurable fun q : ℝ × (ℕ → BranchingNoise) => W (q.1, L) (q.2 k) :=
      hW.comp ((measurable_fst.prodMk measurable_const).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
    simp only [spineSum]
    exact Finset.measurable_sum (Finset.range L) fun k _ => (hprod k).mul (hw k)
  have h' : Measurable fun q : ℕ × (ℝ × (ℕ → BranchingNoise)) => spineSum φ W (q.2.1, q.1) q.2.2 :=
    measurable_from_prod_countable_right fun L => hG L
  have h := h'.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  simpa only [Function.comp_def, Prod.mk.eta] using h

private theorem lintegral_spineSum_aux (P : Measure BranchingNoise) [IsProbabilityMeasure P]
    {φ W : BranchingNoise → ℝ≥0∞} (hφ : Measurable φ) (hW : Measurable W) (L : ℕ) :
    ∫⁻ v, ∑ k ∈ Finset.range L, (∏ k' ∈ (Finset.range L).erase k, φ (v k')) * W (v k)
      ∂(Measure.infinitePi fun _ : ℕ => P) =
      L * ((∫⁻ w, W w ∂P) * (∫⁻ w, φ w ∂P) ^ (L - 1)) := by
  classical
  have hterm (k : ℕ) (hk : k ∈ Finset.range L) :
      ∫⁻ v, (∏ k' ∈ (Finset.range L).erase k, φ (v k')) * W (v k)
        ∂(Measure.infinitePi fun _ : ℕ => P) =
      (∫⁻ w, W w ∂P) * (∫⁻ w, φ w ∂P) ^ (L - 1) := by
    let f : ℕ → BranchingNoise → ℝ≥0∞ := fun k' => if k' = k then W else φ
    have hf (k' : ℕ) : Measurable (f k') := by
      by_cases h : k' = k
      · simp only [f, h, ite_true]
        exact hW
      · simp only [f, h, ite_false]
        exact hφ
    have hprod (v : ℕ → BranchingNoise) :
        (∏ k' ∈ (Finset.range L).erase k, φ (v k')) * W (v k) =
          ∏ k' ∈ Finset.range L, f k' (v k') := by
      rw [← Finset.mul_prod_erase _ _ hk, mul_comm]
      simp only [f, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun k' hk' => ?_
      simp only [Finset.ne_of_mem_erase hk', ite_false]
    simp_rw [hprod]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range L)
      (fun k' (v : ℕ → BranchingNoise) => f k' (v k'))
      (iIndepFun_infinitePi (X := f) hf)
      (fun k' => (hf k').comp (measurable_pi_apply k'))]
    simp_rw [fun k' => (measurePreserving_eval_infinitePi (fun _ : ℕ => P) k').lintegral_comp
      (hf k')]
    rw [← Finset.mul_prod_erase _ _ hk]
    simp only [f, ite_true]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => ∫⁻ w, φ w ∂P) fun k' hk' => by
      simp only [Finset.ne_of_mem_erase hk', ite_false], Finset.prod_const,
      Finset.card_erase_of_mem hk, Finset.card_range]
  rw [lintegral_finsetSum (f := fun k (v : ℕ → BranchingNoise) =>
    (∏ k' ∈ (Finset.range L).erase k, φ (v k')) * W (v k)) _ fun k _ =>
    (Finset.measurable_prod _ fun k' _ => hφ.comp (measurable_pi_apply k')).mul
      (hW.comp (measurable_pi_apply k)),
    Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem lintegral_spineSum (P : Measure BranchingNoise) [IsProbabilityMeasure P]
    {φ : ℝ → BranchingNoise → ℝ≥0∞} {W : ReproductionEvent → BranchingNoise → ℝ≥0∞}
    (x : ReproductionEvent) (hφ : Measurable (φ x.1)) (hW : Measurable (W x)) :
    ∫⁻ v, spineSum φ W x v ∂(Measure.infinitePi fun _ : ℕ => P) =
      x.2 * ((∫⁻ w, W x w ∂P) * (∫⁻ w, φ x.1 w ∂P) ^ (x.2 - 1)) :=
  lintegral_spineSum_aux P hφ hW x.2

private theorem lintegral_spineWeight_succ (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) (j : ℕ) (t : ℝ) {C : Set Lineage}
    (hC : MeasurableSet C) (hfin : ∀ᵐ u ∂noiseLaw r p, (bornBy t u).Finite) :
    ∫⁻ u, spineWeight s (j + 1) t C u ∂noiseLaw r p =
      ∫⁻ x, ENNReal.ofReal (x.2 * pgfFlow r p (t - x.1) s ^ (x.2 - 1)) *
        ∫⁻ w, spineWeight s j (t - x.1) (consLineage x x.1 ⁻¹' C) w ∂noiseLaw r p
        ∂((expMeasure r).prod p) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_noiseLaw r p hr
  have hφ : Measurable fun z : ℝ × BranchingNoise =>
      ENNReal.ofReal (s ^ population (t - z.1) z.2) :=
    ((measurable_from_nat (f := fun n : ℕ => s ^ n)).comp (measurable_population.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))).ennreal_ofReal
  have hW := measurable_spineWeight_shift s j t hC
  have hΨ := measurable_spineSum (φ := fun τ w => ENNReal.ofReal (s ^ population (t - τ) w))
    (W := fun x w => spineWeight s j (t - x.1) (consLineage x x.1 ⁻¹' C) w) hφ hW
  have hcomp := (measurePreserving_rootSplit r p hr).lintegral_comp hΨ
  refine (lintegral_congr_ae ?_).trans (hcomp.trans ?_)
  · filter_upwards [ae_lifetime_pos r p hr, hfin] with u hu hb
    rw [spineWeight_succ hs.1.le j t C hu (aliveSet_finite_of_bornBy hb)]
    rfl
  rw [lintegral_prod _ hΨ.aemeasurable]
  refine lintegral_congr fun x => ?_
  dsimp only
  rw [lintegral_spineSum (noiseLaw r p) x (hφ.comp (measurable_const.prodMk measurable_id))
      (hW.comp (measurable_const.prodMk measurable_id)),
    lintegral_pgf_pow r p hr (t - x.1) hs,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (pgfFlow_nonneg r p _ hs.1.le)]
  ring

private theorem measurable_lineageDensity (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) (t s : ℝ) :
    Measurable fun e : ReproductionEvent =>
      ENNReal.ofReal (lineageIntensity r p (pgfFlow r p) t s e.1 e.2) := by
  have := isProbabilityMeasure_noiseLaw r p hr
  have h := (measurable_markedDensity r p t).comp
    ((measurable_const : Measurable fun _ : ReproductionEvent => s).prodMk measurable_id)
  exact h

private theorem lintegral_markedIntensity (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) (t s : ℝ) {g : ReproductionEvent → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ e, g e ∂markedIntensity r p (pgfFlow r p) t s =
      ∫⁻ τ in Set.Ioo 0 t, ∑' k : ℕ,
        ENNReal.ofReal (lineageIntensity r p (pgfFlow r p) t s τ k) * g (τ, k) := by
  rw [markedIntensity, lintegral_withDensity_eq_lintegral_mul _
    (measurable_lineageDensity r p hr t s) hg,
    lintegral_prod _ ((measurable_lineageDensity r p hr t s).mul hg).aemeasurable]
  simp_rw [lintegral_count]
  rfl

private theorem lintegral_expMeasure_prod (r : ℝ) (p : Measure ℕ) [SFinite p]
    {f : ReproductionEvent → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂((expMeasure r).prod p) =
      ∫⁻ τ, exponentialPDF r τ * ∑' k : ℕ, f (τ, k) * p {k} := by
  rw [lintegral_prod _ hf.aemeasurable,
    show expMeasure r = volume.withDensity (exponentialPDF r) from rfl,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (exponentialPDF r) from (measurable_exponentialPDFReal r).ennreal_ofReal)
      hf.lintegral_prod_right']
  simp_rw [lintegral_countable']
  rfl

private theorem lintegral_spine_step (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) {t s : ℝ} (hs : 0 ≤ s) {g : ReproductionEvent → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (x.2 * pgfFlow r p (t - x.1) s ^ (x.2 - 1)) *
      (if x.1 ≤ t then ENNReal.ofReal (Real.exp (-(r * (t - x.1)))) * g x else 0)
        ∂((expMeasure r).prod p) =
    ENNReal.ofReal (Real.exp (-(r * t))) *
      ∫⁻ x, g x ∂(markedIntensity r p (pgfFlow r p) t s) := by
  have := isProbabilityMeasure_noiseLaw r p hr
  have hF : Measurable fun τ : ℝ => pgfFlow r p (t - τ) s :=
    (measurable_population_pgf (noiseLaw r p)).comp
      ((measurable_const.sub measurable_id).prodMk measurable_const)
  have hm : Measurable fun x : ReproductionEvent =>
      ENNReal.ofReal (x.2 * pgfFlow r p (t - x.1) s ^ (x.2 - 1)) *
        (if x.1 ≤ t then ENNReal.ofReal (Real.exp (-(r * (t - x.1)))) * g x else 0) := by
    refine Measurable.mul ?_ (Measurable.ite (measurableSet_le measurable_fst measurable_const)
      ?_ measurable_const)
    · exact ((measurable_from_nat.comp measurable_snd).mul ((hF.comp measurable_fst).pow
        ((measurable_from_nat (f := fun n : ℕ => n - 1)).comp measurable_snd))).ennreal_ofReal
    · exact (((measurable_const.sub measurable_fst).const_mul r).neg.exp.ennreal_ofReal).mul hg
  rw [lintegral_expMeasure_prod r p hm, lintegral_markedIntensity r p hr t s hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set A : ℝ → ℝ≥0∞ := fun τ => exponentialPDF r τ * ∑' k : ℕ,
    ENNReal.ofReal (k * pgfFlow r p (t - τ) s ^ (k - 1)) *
      (if τ ≤ t then ENNReal.ofReal (Real.exp (-(r * (t - τ)))) * g (τ, k) else 0) * p {k}
    with hA
  have hsupp : A = (Set.Icc 0 t).indicator A := by
    funext τ
    by_cases hτ : τ ∈ Set.Icc 0 t
    · rw [Set.indicator_of_mem hτ]
    · rw [Set.indicator_of_notMem hτ]
      rcases not_and_or.mp hτ with h | h
      · simp only [A, exponentialPDF_eq, ite_eq_right h, ENNReal.ofReal_zero, zero_mul]
      · simp only [A, ite_eq_right h, mul_zero, zero_mul, tsum_zero]
  change ∫⁻ τ, A τ = _
  rw [hsupp, lintegral_indicator measurableSet_Icc,
    setLIntegral_congr (Ioo_ae_eq_Icc (μ := volume)).symm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
  simp only [A, exponentialPDF_eq, ite_eq_left hτ.1.le, ite_eq_left hτ.2.le]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hF0 := pgfFlow_nonneg r p (t - τ) hs (s := s)
  have e1 : ENNReal.ofReal (r * Real.exp (-(r * τ))) *
      ENNReal.ofReal (k * pgfFlow r p (t - τ) s ^ (k - 1)) *
      ENNReal.ofReal (Real.exp (-(r * (t - τ)))) * ENNReal.ofReal (p.real {k}) =
      ENNReal.ofReal (Real.exp (-(r * t))) *
        ENNReal.ofReal (lineageIntensity r p (pgfFlow r p) t s τ k) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hF0 _))),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hF0 _))) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold lineageIntensity
    have he : Real.exp (-(r * τ)) * Real.exp (-(r * (t - τ))) = Real.exp (-(r * t)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [← he]
    ring
  calc ENNReal.ofReal (r * Real.exp (-(r * τ))) *
        (ENNReal.ofReal (k * pgfFlow r p (t - τ) s ^ (k - 1)) *
          (ENNReal.ofReal (Real.exp (-(r * (t - τ)))) * g (τ, k)) * p {k}) =
        (ENNReal.ofReal (r * Real.exp (-(r * τ))) *
          ENNReal.ofReal (k * pgfFlow r p (t - τ) s ^ (k - 1)) *
          ENNReal.ofReal (Real.exp (-(r * (t - τ)))) * ENNReal.ofReal (p.real {k})) * g (τ, k) := by
        rw [ofReal_measureReal (measure_ne_top p {k})]
        ring
    _ = _ := by
        rw [e1]
        ring

/-! ### Ordered event tuples and the spine lemma -/

/-- The lineage with a given event tuple. -/
private abbrev lineageMk (j : ℕ) (y : Fin j → ReproductionEvent) : Lineage := ⟨j, y⟩

private theorem measurableSet_lineageMk {C : Set Lineage} (hC : MeasurableSet C) (j : ℕ) :
    MeasurableSet (lineageMk j ⁻¹' C) :=
  MeasurableSpace.measurableSet_iInf.mp hC j

/-- Event tuples whose times strictly increase. -/
private def ordered (j : ℕ) : Set (Fin j → ReproductionEvent) :=
  {y | StrictMono fun i => (y i).1}

private theorem measurableSet_ordered (j : ℕ) : MeasurableSet (ordered j) := by
  have he : ordered j = ⋂ i : Fin j, ⋂ k : Fin j, {y | i < k → (y i).1 < (y k).1} := by
    ext y
    simp only [ordered, StrictMono, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
  by_cases hik : i < k
  · simp only [hik, true_imp_iff]
    exact measurableSet_lt (measurable_pi_apply i).fst (measurable_pi_apply k).fst
  · simp only [hik, false_imp_iff, Set.ofPred_true]
    exact MeasurableSet.univ

private theorem cons_mem_ordered {j : ℕ} (x : ReproductionEvent) (y : Fin j → ReproductionEvent) :
    (Fin.cons x y : Fin (j + 1) → ReproductionEvent) ∈ ordered (j + 1) ↔
      (∀ i, x.1 < (y i).1) ∧ y ∈ ordered j := by
  simp only [ordered, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i k hik => ?_⟩
    · simpa using h (Fin.succ_pos i)
    · simpa using h (Fin.succ_lt_succ_iff.mpr hik)
  · rintro ⟨h1, h2⟩ i k hik
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact absurd hik (lt_irrefl _)
      | succ k => simpa using h1 k
    | succ i =>
      cases k using Fin.cases with
      | zero => exact absurd hik (Fin.not_lt_zero _)
      | succ k => simpa using h2 (Fin.succ_lt_succ_iff.mp hik)

private theorem measurable_cons_pair (j : ℕ) :
    Measurable fun z : ReproductionEvent × (Fin j → ReproductionEvent) =>
      (Fin.cons z.1 z.2 : Fin (j + 1) → ReproductionEvent) := by
  refine Measurable.of_eval fun i => ?_
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact measurable_fst
  | succ i =>
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply i).comp measurable_snd

private theorem measurable_fin_cons {j : ℕ} (x : ReproductionEvent) :
    Measurable fun y : Fin j → ReproductionEvent =>
      (Fin.cons x y : Fin (j + 1) → ReproductionEvent) :=
  (measurable_cons_pair j).comp (measurable_const.prodMk measurable_id)

private theorem measurable_shiftEvent (τ : ℝ) : Measurable (shiftEvent τ) :=
  (measurable_const.add measurable_fst).prodMk measurable_snd

private theorem measurable_consLineage (x : ReproductionEvent) (τ : ℝ) :
    Measurable (consLineage x τ) := by
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun y : Fin n → ReproductionEvent =>
    (Fin.cons x (fun i => shiftEvent τ (y i)) : Fin (n + 1) → ReproductionEvent)) ⁻¹'
      (lineageMk (n + 1) ⁻¹' A))
  exact ((measurable_fin_cons x).comp (Measurable.of_eval fun i =>
    (measurable_shiftEvent τ).comp (measurable_pi_apply i)))
    (MeasurableSpace.measurableSet_iInf.mp hA (n + 1))

private theorem pi_succ_ordered (μ : Measure ReproductionEvent) [IsFiniteMeasure μ] (j : ℕ)
    {C : Set Lineage} (hC : MeasurableSet C) :
    (Measure.pi fun _ : Fin (j + 1) => μ) (ordered (j + 1) ∩ lineageMk (j + 1) ⁻¹' C) =
      ∫⁻ x, (Measure.pi fun _ : Fin j => μ)
        {y | (Fin.cons x y : Fin (j + 1) → ReproductionEvent) ∈ ordered (j + 1) ∧
          (⟨j + 1, Fin.cons x y⟩ : Lineage) ∈ C} ∂μ := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ) 0
  have hS : MeasurableSet (ordered (j + 1) ∩ lineageMk (j + 1) ⁻¹' C) :=
    (measurableSet_ordered _).inter (measurableSet_lineageMk hC (j + 1))
  rw [← (MeasurePreserving.symm _ hmp).measure_preimage_equiv,
    Measure.prod_apply ((MeasurableEquiv.measurable _) hS)]
  refine lintegral_congr fun x => ?_
  congr 1
  ext y
  have h : (Fin.insertNthEquiv (fun _ => ReproductionEvent) 0) (x, y) = Fin.cons x y :=
    Fin.insertNth_zero' x y
  simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply, Set.mem_inter_iff,
    Set.mem_ofPred_eq, h, lineageMk]

private theorem markedIntensity_restrict_shift (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) (t s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (markedIntensity r p (pgfFlow r p) t s).restrict {e | τ < e.1} =
      (markedIntensity r p (pgfFlow r p) (t - τ) s).map (shiftEvent τ) := by
  ext A hA
  have hlt : MeasurableSet {e : ReproductionEvent | τ < e.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hA' : MeasurableSet (shiftEvent τ ⁻¹' A) := (measurable_shiftEvent τ) hA
  rw [Measure.restrict_apply hA, Measure.map_apply (measurable_shiftEvent τ) hA,
    ← lintegral_indicator_one (hA.inter hlt), ← lintegral_indicator_one hA',
    lintegral_markedIntensity r p hr t s (measurable_one.indicator (hA.inter hlt)),
    lintegral_markedIntensity r p hr (t - τ) s (measurable_one.indicator hA'),
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  conv_lhs => rw [← lintegral_add_left_eq_self _ τ]
  refine lintegral_congr fun a => ?_
  by_cases ha : a ∈ Set.Ioo 0 (t - τ)
  · have ha' : τ + a ∈ Set.Ioo 0 t := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    rw [Set.indicator_of_mem ha', Set.indicator_of_mem ha]
    refine tsum_congr fun k => ?_
    have hli : lineageIntensity r p (pgfFlow r p) t s (τ + a) k =
        lineageIntensity r p (pgfFlow r p) (t - τ) s a k := by
      simp only [lineageIntensity, sub_sub]
    rw [hli]
    congr 1
    have hmem : (τ + a, k) ∈ A ∩ {e : ReproductionEvent | τ < e.1} ↔
        (a, k) ∈ shiftEvent τ ⁻¹' A := by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, shiftEvent]
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith [ha.1]⟩⟩
    by_cases h : (a, k) ∈ shiftEvent τ ⁻¹' A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hmem.mp h'))]
  · rw [Set.indicator_of_notMem ha]
    by_cases ha' : τ + a ∈ Set.Ioo 0 t
    · rw [Set.indicator_of_mem ha']
      refine tsum_eq_zero_iff.mpr fun k => ?_
      have hout : (τ + a, k) ∉ A ∩ {e : ReproductionEvent | τ < e.1} := by
        rintro ⟨-, h⟩
        exact ha ⟨by simpa using h, by linarith [ha'.2]⟩
      rw [Set.indicator_of_notMem hout, mul_zero]
    · rw [Set.indicator_of_notMem ha']

private theorem pi_section_shift (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p] (hr : 0 < r)
    {t s : ℝ} (hs : s ∈ Set.Ioo 0 1) (j : ℕ) (x : ReproductionEvent) (hx0 : 0 ≤ x.1)
    (hxt : x.1 ≤ t) {C : Set Lineage} (hC : MeasurableSet C) :
    (Measure.pi fun _ : Fin j => markedIntensity r p (pgfFlow r p) t s)
      {y | (Fin.cons x y : Fin (j + 1) → ReproductionEvent) ∈ ordered (j + 1) ∧
        (⟨j + 1, Fin.cons x y⟩ : Lineage) ∈ C} =
    (Measure.pi fun _ : Fin j => markedIntensity r p (pgfFlow r p) (t - x.1) s)
      (ordered j ∩ lineageMk j ⁻¹' (consLineage x x.1 ⁻¹' C)) := by
  have := isFiniteMeasure_markedIntensity r p t hr (hx0.trans hxt) hs
  have := isFiniteMeasure_markedIntensity r p (t - x.1) hr (sub_nonneg.mpr hxt) hs
  let W : Set (Fin j → ReproductionEvent) :=
    {y | y ∈ ordered j ∧ (⟨j + 1, Fin.cons x y⟩ : Lineage) ∈ C}
  have hW : MeasurableSet W := (measurableSet_ordered j).inter
    ((measurable_fin_cons x) (measurableSet_lineageMk hC (j + 1)))
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin j => {e : ReproductionEvent | x.1 < e.1}) :=
    MeasurableSet.univ_pi fun _ => measurableSet_lt measurable_const measurable_fst
  have hset : {y | (Fin.cons x y : Fin (j + 1) → ReproductionEvent) ∈ ordered (j + 1) ∧
      (⟨j + 1, Fin.cons x y⟩ : Lineage) ∈ C} =
      W ∩ Set.univ.pi fun _ => {e : ReproductionEvent | x.1 < e.1} := by
    ext y
    simp only [Set.mem_ofPred_eq, cons_mem_ordered, Set.mem_inter_iff, Set.mem_univ_pi, W]
    tauto
  rw [hset, ← Measure.restrict_apply' hbox, Measure.restrict_pi_pi,
    markedIntensity_restrict_shift r p hr t s hx0,
    ← Measure.pi_map_pi (μ := fun _ : Fin j => markedIntensity r p (pgfFlow r p) (t - x.1) s)
      (fun _ => (measurable_shiftEvent x.1).aemeasurable),
    Measure.map_apply (Measurable.of_eval
      (f := fun (y : Fin j → ReproductionEvent) i => shiftEvent x.1 (y i)) fun i =>
      (measurable_shiftEvent x.1).comp (measurable_pi_apply i)) hW]
  congr 1
  ext y
  simp only [W, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, ordered, consLineage]
  have hmono : StrictMono (fun i => (shiftEvent x.1 (y i)).1) ↔ StrictMono fun i => (y i).1 := by
    simp only [shiftEvent]
    exact ⟨fun h a b hab => by linarith [h hab], fun h a b hab => by linarith [h hab]⟩
  rw [hmono]

private theorem lintegral_spineWeight_zero (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) {C : Set Lineage} (hC : MeasurableSet C)
    (μ : Measure ReproductionEvent) :
    ∫⁻ u, spineWeight s 0 t C u ∂noiseLaw r p =
      ENNReal.ofReal (Real.exp (-(r * t))) *
        (Measure.pi fun _ : Fin 0 => μ) (ordered 0 ∩ lineageMk 0 ⁻¹' C) := by
  have := isProbabilityMeasure_noiseLaw r p hr
  let R : Set BranchingNoise := {u | t < (u []).1}
  have hR : MeasurableSet R := measurableSet_lt measurable_const (measurable_pi_apply []).fst
  let x0 : Fin 0 → ReproductionEvent := isEmptyElim
  have hval : ∀ᵐ u ∂noiseLaw r p, spineWeight s 0 t C u =
      R.indicator (fun _ => C.indicator 1 (⟨0, x0⟩ : Lineage)) u := by
    filter_upwards [ae_lifetime_pos r p hr] with u hu
    by_cases hroot : u ∈ R
    · rw [Set.indicator_of_mem hroot]
      have he := extant_eq_singleton_of_root_alive hu ht hroot
      have hv : vertexLineage u [] = ⟨0, x0⟩ := congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
      simp only [spineWeight, population, he, Finset.card_singleton, Finset.sum_singleton,
        List.length_nil, ite_true, Nat.sub_self, pow_zero, ENNReal.ofReal_one, one_mul, hv]
    · rw [Set.indicator_of_notMem hroot]
      unfold spineWeight
      rw [Finset.sum_eq_zero fun a ha => ?_, mul_zero]
      rw [ite_eq_right_iff]
      intro hlen
      obtain rfl := List.length_eq_zero_iff.mp hlen
      exact absurd (root_alive_of_mem_extant ha) hroot
  rw [lintegral_congr_ae hval, lintegral_indicator_const hR, Measure.pi_of_empty (x := x0),
    Measure.dirac_apply' _ ((measurableSet_ordered 0).inter
      (measurableSet_lineageMk hC 0)),
    ← ofReal_measureReal (measure_ne_top _ R), lifetime_tail r p t hr ht [], mul_comm]
  congr 1
  have hord : x0 ∈ ordered 0 := by
    intro a
    exact Fin.elim0 a
  by_cases hc : (⟨0, x0⟩ : Lineage) ∈ C
  · have hm : x0 ∈ ordered 0 ∩ lineageMk 0 ⁻¹' C := by
      simp only [Set.mem_inter_iff, Set.mem_preimage, lineageMk]
      exact ⟨hord, hc⟩
    rw [Set.indicator_of_mem hc, Set.indicator_of_mem hm]
    rfl
  · have hm : x0 ∉ ordered 0 ∩ lineageMk 0 ⁻¹' C := by
      simp only [Set.mem_inter_iff, Set.mem_preimage, lineageMk]
      exact fun h => hc h.2
    rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hm]

/-- The spine lemma: the weighted law of depth-`j` lineages is `e^{-rt}` times the
`j`-fold product of the marked intensity on time-ordered tuples. -/
private theorem lintegral_spineWeight (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) (j : ℕ) :
    ∀ (t : ℝ) (C : Set Lineage), 0 ≤ t → (∀ᵐ u ∂noiseLaw r p, (bornBy t u).Finite) →
      MeasurableSet C →
      ∫⁻ u, spineWeight s j t C u ∂noiseLaw r p = ENNReal.ofReal (Real.exp (-(r * t))) *
        (Measure.pi fun _ : Fin j => markedIntensity r p (pgfFlow r p) t s)
          (ordered j ∩ lineageMk j ⁻¹' C) := by
  induction j with
  | zero =>
    intro t C ht _ hC
    exact lintegral_spineWeight_zero r p hr s ht hC _
  | succ j ih =>
    intro t C ht hfin hC
    have := isProbabilityMeasure_noiseLaw r p hr
    have := isProbabilityMeasure_expMeasure hr
    have := isFiniteMeasure_markedIntensity r p t hr ht hs
    have hS : MeasurableSet ((fun z : ReproductionEvent × (Fin j → ReproductionEvent) =>
        (Fin.cons z.1 z.2 : Fin (j + 1) → ReproductionEvent)) ⁻¹'
          (ordered (j + 1) ∩ lineageMk (j + 1) ⁻¹' C)) :=
      (measurable_cons_pair j) ((measurableSet_ordered _).inter
        (measurableSet_lineageMk hC (j + 1)))
    have hK : Measurable fun x : ReproductionEvent =>
        (Measure.pi fun _ : Fin j => markedIntensity r p (pgfFlow r p) t s)
          {y | (Fin.cons x y : Fin (j + 1) → ReproductionEvent) ∈ ordered (j + 1) ∧
            (⟨j + 1, Fin.cons x y⟩ : Lineage) ∈ C} := by
      have hfun : (fun x : ReproductionEvent =>
          (Measure.pi fun _ : Fin j => markedIntensity r p (pgfFlow r p) t s)
            {y | (Fin.cons x y : Fin (j + 1) → ReproductionEvent) ∈ ordered (j + 1) ∧
              (⟨j + 1, Fin.cons x y⟩ : Lineage) ∈ C}) = fun x =>
          (Measure.pi fun _ : Fin j => markedIntensity r p (pgfFlow r p) t s)
            (Prod.mk x ⁻¹' ((fun z : ReproductionEvent × (Fin j → ReproductionEvent) =>
              (Fin.cons z.1 z.2 : Fin (j + 1) → ReproductionEvent)) ⁻¹'
                (ordered (j + 1) ∩ lineageMk (j + 1) ⁻¹' C))) := by
        funext x
        congr 1
      rw [hfun]
      exact measurable_measure_prodMk_left hS
    have hpos : ∀ᵐ x ∂((expMeasure r).prod p), 0 < x.1 := by
      rw [ae_iff]
      have he : {x : ReproductionEvent | ¬0 < x.1} = Set.Iic 0 ×ˢ Set.univ := by
        ext x
        simp
      rw [he, Measure.prod_prod, expMeasure_Iic r 0 hr le_rfl]
      simp
    rw [lintegral_spineWeight_succ r p hr hs j t hC hfin, pi_succ_ordered _ j hC,
      ← lintegral_spine_step r p hr hs.1.le hK]
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with x hx
    congr 1
    split_ifs with hxt
    · have hfin' : ∀ᵐ u ∂noiseLaw r p, (bornBy (t - x.1) u).Finite :=
        hfin.mono fun u hu => hu.subset fun a ha => ⟨ha.1, ha.2.trans (by linarith)⟩
      rw [ih (t - x.1) _ (by linarith) hfin' ((measurable_consLineage x x.1) hC),
        pi_section_shift r p hr hs j x hx.le hxt hC]
    · rw [lintegral_congr_ae (g := fun _ => 0) (by
        filter_upwards [ae_lifetime_pos r p hr] with u hu
        simp [spineWeight, extant_eq_empty_of_neg hu (by linarith : t - x.1 < 0)]),
        lintegral_zero]

/-! ### Summing over depths and fixing the offspring sizes -/

private theorem lintegral_weighted_lineages (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) {T : ℝ} (hT : 0 ≤ T)
    (hfinite : ∀ᵐ u ∂noiseLaw r p, (bornBy T u).Finite) {C : Set Lineage}
    (hC : MeasurableSet C) :
    ∫⁻ u, ENNReal.ofReal (s ^ (population T u - 1)) *
        ∑ a ∈ extant T u, C.indicator 1 (vertexLineage u a) ∂noiseLaw r p =
      ENNReal.ofReal (Real.exp (-(r * T))) * ∑' j,
        (Measure.pi fun _ : Fin j => markedIntensity r p (pgfFlow r p) T s)
          (ordered j ∩ lineageMk j ⁻¹' C) := by
  have hsplit (u : BranchingNoise) : ENNReal.ofReal (s ^ (population T u - 1)) *
      ∑ a ∈ extant T u, C.indicator 1 (vertexLineage u a) = ∑' j, spineWeight s j T C u := by
    unfold spineWeight
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_eq_single a.length fun j hj => by simp [Ne.symm hj]]
    simp
  simp_rw [hsplit]
  rw [lintegral_tsum fun j => (measurable_spineWeight s j T hC).aemeasurable,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => lintegral_spineWeight r p hr hs j T C hT hfinite hC

private theorem lintegral_pi_prod (μ : Measure ℝ) [SigmaFinite μ] :
    ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ t, ∏ i, f i (t i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ x, f i x ∂μ
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hg : Measurable fun t : Fin (n + 1) → ℝ => ∏ i, f i (t i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [← (MeasurePreserving.symm _ hmp).lintegral_comp hg,
      lintegral_prod (fun z : ℝ × (Fin n → ℝ) =>
        ∏ i, f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z i))
        (hg.comp (MeasurableEquiv.measurable _)).aemeasurable]
    have hpt (x : ℝ) (y : Fin n → ℝ) :
        ∏ i, f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (x, y) i) =
          f 0 x * ∏ i : Fin n, f i.succ (y i) := by
      have h : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (x, y) =
          Fin.cons x y := Fin.insertNth_zero' x y
      rw [h, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have hinner (x : ℝ) : ∫⁻ y, f 0 x * ∏ i : Fin n, f i.succ (y i)
        ∂(Measure.pi fun _ : Fin n => μ) = f 0 x * ∏ i : Fin n, ∫⁻ z, f i.succ z ∂μ := by
      rw [lintegral_const_mul (f := fun y : Fin n → ℝ => ∏ i : Fin n, f i.succ (y i)) _
        (Finset.measurable_prod _ fun (i : Fin n) _ => (hf i.succ).comp (measurable_pi_apply i)),
        lintegral_pi_prod μ n (fun i => f i.succ) (fun i => hf i.succ)]
    simp_rw [hpt, hinner]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

private theorem withDensity_pi_eq (n : ℕ) (ρ : Fin n → ℝ → ℝ≥0∞) (hρ : ∀ i, Measurable (ρ i))
    [∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (ρ i))] :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity (ρ i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun t => ∏ i, ρ i (t i)) := by
  classical
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator
    (MeasurableSet.univ_pi hS), volume_pi]
  have hpt : (Set.univ.pi S).indicator (fun t => ∏ i, ρ i (t i)) =
      fun t => ∏ i, (S i).indicator (ρ i) (t i) := by
    funext t
    by_cases ht : t ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem ht]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (Set.mem_univ_pi.mp ht i) _).symm
    · rw [Set.indicator_of_notMem ht]
      obtain ⟨i, hi⟩ : ∃ i, t i ∉ S i :=
        not_forall.mp fun h => ht (Set.mem_univ_pi.mpr h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hpt, lintegral_pi_prod volume n _ fun i => (hρ i).indicator (hS i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hS i), lintegral_indicator (hS i)]

/-- The density in time of size-`ℓ` events of the marked intensity. -/
private noncomputable def markDensity (r : ℝ) (p : Measure ℕ) (T s : ℝ) (ℓ : ℕ) (τ : ℝ) : ℝ :=
  (Set.Ioo 0 T).indicator (fun τ => lineageIntensity r p (pgfFlow r p) T s τ ℓ) τ

private theorem measurable_lineageIntensity_joint (r : ℝ) (p : Measure ℕ)
    [IsProbabilityMeasure p] (hr : 0 < r) (T : ℝ) (ℓ : ℕ) :
    Measurable fun z : ℝ × ℝ => lineageIntensity r p (pgfFlow r p) T z.1 z.2 ℓ := by
  have := isProbabilityMeasure_noiseLaw r p hr
  exact measurable_const.mul (((measurable_population_pgf (noiseLaw r p)).comp
    ((measurable_const.sub measurable_snd).prodMk measurable_fst)).pow_const _)

private theorem measurable_markDensity_joint (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) (T : ℝ) (ℓ : ℕ) :
    Measurable fun z : ℝ × ℝ => markDensity r p T z.1 ℓ z.2 := by
  have he : (fun z : ℝ × ℝ => markDensity r p T z.1 ℓ z.2) =
      (Prod.snd ⁻¹' Set.Ioo 0 T).indicator
        (fun z => lineageIntensity r p (pgfFlow r p) T z.1 z.2 ℓ) := by
    funext z
    rfl
  rw [he]
  exact (measurable_lineageIntensity_joint r p hr T ℓ).indicator
    (measurableSet_Ioo.preimage measurable_snd)

private theorem markedIntensity_restrict_size (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) (T s : ℝ) (ℓ : ℕ) :
    (markedIntensity r p (pgfFlow r p) T s).restrict {e | e.2 = ℓ} =
      ((volume : Measure ℝ).withDensity
        (fun τ => ENNReal.ofReal (markDensity r p T s ℓ τ))).map (fun τ => (τ, ℓ)) := by
  ext A hA
  have hl : MeasurableSet {e : ReproductionEvent | e.2 = ℓ} :=
    measurable_snd (measurableSet_singleton ℓ)
  have hm : Measurable fun τ : ℝ => (τ, ℓ) := measurable_id.prodMk measurable_const
  have hpre : MeasurableSet ((fun τ : ℝ => (τ, ℓ)) ⁻¹' A) := hm hA
  rw [Measure.restrict_apply hA, Measure.map_apply hm hA, withDensity_apply _ hpre,
    ← lintegral_indicator_one (hA.inter hl),
    lintegral_markedIntensity r p hr T s (measurable_one.indicator (hA.inter hl)),
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hpre]
  refine lintegral_congr fun τ => ?_
  by_cases hτ : τ ∈ Set.Ioo 0 T
  · rw [Set.indicator_of_mem hτ, tsum_eq_single ℓ ?_]
    · by_cases hτA : (τ, ℓ) ∈ A
      · rw [Set.indicator_of_mem (show (τ, ℓ) ∈ A ∩ {e | e.2 = ℓ} from ⟨hτA, rfl⟩),
          Set.indicator_of_mem (show τ ∈ (fun τ => (τ, ℓ)) ⁻¹' A from hτA)]
        simp [markDensity, Set.indicator_of_mem hτ]
      · rw [Set.indicator_of_notMem (show (τ, ℓ) ∉ A ∩ {e | e.2 = ℓ} from fun h => hτA h.1),
          Set.indicator_of_notMem (show τ ∉ (fun τ => (τ, ℓ)) ⁻¹' A from hτA), mul_zero]
    · intro k hk
      rw [Set.indicator_of_notMem (show (τ, k) ∉ A ∩ {e | e.2 = ℓ} from fun h => hk h.2),
        mul_zero]
  · rw [Set.indicator_of_notMem hτ]
    by_cases hτA : τ ∈ (fun τ => (τ, ℓ)) ⁻¹' A
    · rw [Set.indicator_of_mem hτA]
      simp [markDensity, Set.indicator_of_notMem hτ]
    · rw [Set.indicator_of_notMem hτA]

private theorem pi_markedIntensity_sizes (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Set.Ioo 0 1) (j : ℕ) (sizes : Fin j → ℕ)
    {S : Set (Fin j → ℝ)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin j => markedIntensity r p (pgfFlow r p) T s)
        {y | (∀ i, (y i).2 = sizes i) ∧ (fun i => (y i).1) ∈ S} =
      ∫⁻ t in S, ∏ i, ENNReal.ofReal (markDensity r p T s (sizes i) (t i)) := by
  have := isFiniteMeasure_markedIntensity r p T hr hT hs
  have hm (ℓ : ℕ) : Measurable fun τ : ℝ => (τ, ℓ) := measurable_id.prodMk measurable_const
  have hres (i : Fin j) := markedIntensity_restrict_size r p hr T s (sizes i)
  have hfin (i : Fin j) : IsFiniteMeasure ((volume : Measure ℝ).withDensity
      (fun τ => ENNReal.ofReal (markDensity r p T s (sizes i) τ))) := by
    constructor
    rw [← Set.preimage_univ (f := fun τ : ℝ => (τ, sizes i)),
      ← Measure.map_apply (hm (sizes i)) MeasurableSet.univ, ← hres i]
    exact measure_lt_top _ _
  have hbox : MeasurableSet
      (Set.univ.pi fun i : Fin j => {e : ReproductionEvent | e.2 = sizes i}) :=
    MeasurableSet.univ_pi fun i => measurable_snd (measurableSet_singleton _)
  have hset : {y : Fin j → ReproductionEvent | (∀ i, (y i).2 = sizes i) ∧ (fun i => (y i).1) ∈ S} =
      (fun y : Fin j → ReproductionEvent => fun i => (y i).1) ⁻¹' S ∩
        Set.univ.pi fun i => {e : ReproductionEvent | e.2 = sizes i} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ_pi]
    tauto
  have htimes : Measurable fun y : Fin j → ReproductionEvent => fun i => (y i).1 :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  rw [hset, ← Measure.restrict_apply' hbox, Measure.restrict_pi_pi,
    show (fun i : Fin j => (markedIntensity r p (pgfFlow r p) T s).restrict
      {e | e.2 = sizes i}) = fun i => ((volume : Measure ℝ).withDensity
        (fun τ => ENNReal.ofReal (markDensity r p T s (sizes i) τ))).map
          (fun τ => (τ, sizes i)) from funext hres,
    ← Measure.pi_map_pi (fun i => (hm (sizes i)).aemeasurable),
    Measure.map_apply (Measurable.of_eval (f := fun (x : Fin j → ℝ) i => (x i, sizes i))
      fun i => (hm (sizes i)).comp (measurable_pi_apply i)) (htimes hS),
    withDensity_pi_eq j (fun i τ => ENNReal.ofReal (markDensity r p T s (sizes i) τ))
      fun i => ((measurable_markDensity_joint r p hr T (sizes i)).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal]
  exact withDensity_apply _ hS

/-! ### The joint density of the ordered event times -/

private theorem eventAt_mk {j : ℕ} (y : Fin j → ReproductionEvent) (i : Fin j) :
    eventAt ⟨j, y⟩ i.val = y i := by
  simp [eventAt]

private theorem measurableSet_strictMono (j : ℕ) :
    MeasurableSet {t : Fin j → ℝ | StrictMono t} := by
  have he : {t : Fin j → ℝ | StrictMono t} =
      ⋂ i : Fin j, ⋂ k : Fin j, {t | i < k → t i < t k} := by
    ext t
    simp only [StrictMono, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
  by_cases hik : i < k
  · simp only [hik, true_imp_iff]
    exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply k)
  · simp only [hik, false_imp_iff, Set.ofPred_true]
    exact MeasurableSet.univ

private theorem lineageIntensity_bounds (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (hr : 0 < r) {T t s : ℝ} (ht : t ∈ Set.Ioo 0 T) (hs : s ∈ Set.Ioo 0 1) (ℓ : ℕ) :
    0 ≤ lineageIntensity r p (pgfFlow r p) T s t ℓ ∧
      lineageIntensity r p (pgfFlow r p) T s t ℓ ≤ r * ℓ := by
  have hF0 := pgfFlow_nonneg r p (T - t) hs.1.le
  have hF1 : pgfFlow r p (T - t) s ≤ 1 :=
    (population_pgf_le r p hr ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1.le⟩ hs).trans
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hs.2.le) (Real.exp_pos _).le))
  have hp1 : p.real {ℓ} ≤ 1 := measureReal_le_one
  have hp0 : 0 ≤ p.real {ℓ} := measureReal_nonneg
  have hrl : 0 ≤ r * ℓ := mul_nonneg hr.le (Nat.cast_nonneg _)
  unfold lineageIntensity
  refine ⟨mul_nonneg (mul_nonneg hrl hp0) (pow_nonneg hF0 _), ?_⟩
  calc r * ℓ * p.real {ℓ} * pgfFlow r p (T - t) s ^ (ℓ - 1) ≤ r * ℓ * 1 :=
        mul_le_mul (mul_le_of_le_one_right hrl hp1) (pow_le_one₀ hF0 hF1) (pow_nonneg hF0 _) hrl
    _ = r * ℓ := mul_one _

private theorem uniform_lineage_joint_law (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p]
    (T : ℝ) (hr : 0 < r) (hT : 0 ≤ T) (hfinite : ∀ᵐ u ∂noiseLaw r p, (bornBy T u).Finite)
    (j : ℕ) (sizes : Fin j → ℕ) :
    Measure.map (fun h : Lineage => fun i : Fin j => (eventAt h i.val).1)
      (((cond (noiseLaw r p) {u | 1 ≤ population T u}).bind (uniformLineageLaw T)).restrict
        {h | h.1 = j ∧ ∀ i : Fin j, (eventAt h i.val).2 = sizes i}) =
    jointTimeLaw r p (pgfFlow r p) T j sizes := by
  classical
  have := isProbabilityMeasure_noiseLaw r p hr
  have htimes : Measurable (fun h : Lineage => fun i : Fin j => (eventAt h i.val).1) :=
    Measurable.of_eval fun i => (measurable_eventAt i.val).fst
  have hsurv := survival_real_eq r p T
  have hpos : 0 < 1 - pgfFlow r p T 0 := by
    rw [← hsurv]
    exact ((Real.exp_pos _).trans_le (pop_one_lower_bound r p T hr hT)).trans_le
      (measureReal_mono fun _ hu => hu.ge)
  have hM := measurableSet_strictMono j
  ext B hB
  have hC : MeasurableSet ((fun h : Lineage => fun i : Fin j => (eventAt h i.val).1) ⁻¹' B ∩
      {h | h.1 = j ∧ ∀ i : Fin j, (eventAt h i.val).2 = sizes i}) :=
    (htimes hB).inter (measurableSet_markSequence j sizes)
  rw [Measure.map_apply htimes hB, Measure.restrict_apply (htimes hB),
    conditioned_uniform_lintegral _ _ hC]
  have hslice : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ u, ENNReal.ofReal (s ^ (population T u - 1)) * ∑ a ∈ extant T u,
        ((fun h : Lineage => fun i : Fin j => (eventAt h i.val).1) ⁻¹' B ∩
          {h | h.1 = j ∧ ∀ i : Fin j, (eventAt h i.val).2 = sizes i}).indicator 1
            (vertexLineage u a) ∂noiseLaw r p =
      ENNReal.ofReal (Real.exp (-(r * T))) * ∫⁻ t in B ∩ {t | StrictMono t},
        ∏ i, ENNReal.ofReal (markDensity r p T s (sizes i) (t i)) := by
    intro s hs
    rw [lintegral_weighted_lineages r p hr hs hT hfinite hC, tsum_eq_single j ?_]
    · congr 1
      rw [← pi_markedIntensity_sizes r p hr hT hs j sizes (hB.inter hM)]
      congr 1
      ext y
      simp only [ordered, lineageMk, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        eventAt_mk, true_and]
      tauto
    · intro j' hj'
      have he : ordered j' ∩ lineageMk j' ⁻¹' ((fun h : Lineage =>
          fun i : Fin j => (eventAt h i.val).1) ⁻¹' B ∩
            {h | h.1 = j ∧ ∀ i : Fin j, (eventAt h i.val).2 = sizes i}) = ∅ := by
        ext y
        simp only [lineageMk, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h => hj' h.2.2.1
      rw [he, measure_empty]
  have hPA : noiseLaw r p {u | 1 ≤ population T u} = ENNReal.ofReal (1 - pgfFlow r p T 0) := by
    rw [← ofReal_measureReal (measure_ne_top _ _), hsurv]
  have hk : (ENNReal.ofReal (1 - pgfFlow r p T 0))⁻¹ * ENNReal.ofReal (Real.exp (-(r * T))) =
      ENNReal.ofReal (Real.exp (-r * T) / (1 - pgfFlow r p T 0)) := by
    rw [neg_mul, ENNReal.ofReal_div_of_pos hpos, ENNReal.div_eq_inv_mul]
  have hinv : (ENNReal.ofReal (1 - pgfFlow r p T 0))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'
  set k := ENNReal.ofReal (Real.exp (-r * T) / (1 - pgfFlow r p T 0)) with hkdef
  set Φ : ℝ → (Fin j → ℝ) → ℝ≥0∞ := fun s t =>
    ∏ i, ENNReal.ofReal (markDensity r p T s (sizes i) (t i)) with hΦ
  have hmeas : Measurable (Function.uncurry fun s t =>
      {t : Fin j → ℝ | StrictMono t}.indicator (fun t => k * Φ s t) t) := by
    have he : (Function.uncurry fun s t =>
        {t : Fin j → ℝ | StrictMono t}.indicator (fun t => k * Φ s t) t) =
        (Prod.snd ⁻¹' {t : Fin j → ℝ | StrictMono t}).indicator
          (fun z : ℝ × (Fin j → ℝ) => k * Φ z.1 z.2) := by
      funext z
      rfl
    rw [he]
    exact (measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      ((measurable_markDensity_joint r p hr T (sizes i)).comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd))).ennreal_ofReal)).indicator
      (hM.preimage measurable_snd)
  rw [setLIntegral_congr_fun measurableSet_Ioo hslice, jointTimeLaw, withDensity_apply _ hB, hPA]
  calc (ENNReal.ofReal (1 - pgfFlow r p T 0))⁻¹ * ∫⁻ s in Set.Ioo 0 1,
        ENNReal.ofReal (Real.exp (-(r * T))) * ∫⁻ t in B ∩ {t | StrictMono t}, Φ s t
      = ∫⁻ s in Set.Ioo 0 1, ∫⁻ t in B,
          {t : Fin j → ℝ | StrictMono t}.indicator (fun t => k * Φ s t) t := by
        rw [← lintegral_const_mul' _ _ hinv]
        refine lintegral_congr fun s => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ hinv,
          Set.inter_comm B, ← Measure.restrict_restrict hM, ← lintegral_indicator hM]
        simp_rw [← mul_assoc, hk]
    _ = ∫⁻ t in B, ∫⁻ s in Set.Ioo 0 1,
          {t : Fin j → ℝ | StrictMono t}.indicator (fun t => k * Φ s t) t :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun hB fun t _ => ?_
        by_cases hmono : StrictMono t
        · have h1 (s : ℝ) : {t : Fin j → ℝ | StrictMono t}.indicator (fun t => k * Φ s t) t =
              k * Φ s t := Set.indicator_of_mem hmono _
          simp_rw [h1]
          by_cases hin : ∀ i, t i ∈ Set.Ioo 0 T
          · rw [ite_eq_left (show (∀ i, t i ∈ Set.Ioo 0 T) ∧ StrictMono t from ⟨hin, hmono⟩)]
            have hb (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (i : Fin j) :=
              lineageIntensity_bounds r p hr (hin i) hs (sizes i)
            have hint : Integrable (fun s => ∏ i, lineageIntensity r p (pgfFlow r p) T s (t i)
                (sizes i)) ((volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
              refine Integrable.of_bound (Finset.measurable_prod _ fun i _ =>
                (measurable_lineageIntensity_joint r p hr T (sizes i)).comp
                  (measurable_id.prodMk measurable_const)).aestronglyMeasurable
                (∏ i, r * (sizes i : ℝ)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hb s hs i).1)]
              exact Finset.prod_le_prod₀ (fun i _ => (hb s hs i).1) (fun i _ => (hb s hs i).2)
            have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo 0 1)] fun s =>
                ∏ i, lineageIntensity r p (pgfFlow r p) T s (t i) (sizes i) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              exact Finset.prod_nonneg fun i _ => (hb s hs i).1
            rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun s => k * ENNReal.ofReal
              (∏ i, lineageIntensity r p (pgfFlow r p) T s (t i) (sizes i))) fun s hs => by
                simp only [hΦ]
                rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (hb s hs i).1]
                congr 1
                refine Finset.prod_congr rfl fun i _ => ?_
                rw [markDensity, Set.indicator_of_mem (hin i)],
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal hint hnn]
            exact (ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hpos.le)).symm
          · obtain ⟨i, hi⟩ := not_forall.mp hin
            have hzero (s : ℝ) : Φ s t = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (by
                rw [markDensity, Set.indicator_of_notMem hi, ENNReal.ofReal_zero])
            simp only [hzero, mul_zero, lintegral_zero, hin, false_and, ite_false]
        · simp only [Set.indicator_of_notMem (show t ∉ {t : Fin j → ℝ | StrictMono t} from hmono),
            lintegral_zero, hmono, and_false, ite_false]

/-! ### Symmetrization and the mixed Poisson law -/

private theorem measurable_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable fun y : Fin n → ReproductionEvent => y ∘ σ :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i)

private theorem measurePreserving_comp_perm (ν : Measure ReproductionEvent) [IsFiniteMeasure ν]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun y : Fin n → ReproductionEvent => y ∘ σ)
      (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  refine ⟨measurable_comp_perm σ, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply (measurable_comp_perm σ) (MeasurableSet.univ_pi hS)]
  have he : (fun y : Fin n → ReproductionEvent => y ∘ σ) ⁻¹' Set.univ.pi S =
      Set.univ.pi fun i => S (σ.symm i) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h i
      simpa using h (σ.symm i)
    · intro h i
      simpa using h (σ i)
  rw [he, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => ν (S i))

private theorem pi_time_tie_null (ν : Measure ReproductionEvent) [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ, ν {e | e.1 = c} = 0) {n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    (Measure.pi fun _ : Fin n => ν) {y | (y i).1 = (y k).1} = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hik.symm
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i
  have hS : MeasurableSet
      {y : Fin (m + 1) → ReproductionEvent | (y i).1 = (y (i.succAbove k')).1} :=
    measurableSet_eq_fun (measurable_pi_apply i).fst (measurable_pi_apply _).fst
  rw [← (MeasurePreserving.symm _ hmp).measure_preimage_equiv,
    Measure.prod_apply ((MeasurableEquiv.measurable _) hS)]
  have hz (x : ReproductionEvent) : (Measure.pi fun _ : Fin m => ν)
      (Prod.mk x ⁻¹' ((MeasurableEquiv.piFinSuccAbove (fun _ => ReproductionEvent) i).symm ⁻¹'
        {y | (y i).1 = (y (i.succAbove k')).1})) = 0 := by
    have he : Prod.mk x ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ => ReproductionEvent) i).symm ⁻¹'
          {y | (y i).1 = (y (i.succAbove k')).1}) = Function.eval k' ⁻¹' {e | e.1 = x.1} := by
      ext z
      have h : (MeasurableEquiv.piFinSuccAbove (fun _ => ReproductionEvent) i).symm (x, z) =
          Fin.insertNth i x z := rfl
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.eval, h, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      exact eq_comm
    rw [he]
    exact Measure.pi_eval_preimage_null _ (hν x.1)
  simp only [hz, lintegral_zero]

private theorem pi_not_injective_null (ν : Measure ReproductionEvent) [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ, ν {e | e.1 = c} = 0) (n : ℕ) :
    (Measure.pi fun _ : Fin n => ν) {y | ¬Function.Injective fun i => (y i).1} = 0 := by
  have hsub : {y : Fin n → ReproductionEvent | ¬Function.Injective fun i => (y i).1} ⊆
      ⋃ i : Fin n, ⋃ k : Fin n, ⋃ (_ : i ≠ k), {y | (y i).1 = (y k).1} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall, exists_prop] at hy
    obtain ⟨i, k, h, hne⟩ := hy
    simp only [Set.mem_iUnion]
    exact ⟨i, k, hne, h⟩
  exact measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun k =>
    measure_iUnion_null fun hik => pi_time_tie_null ν hν hik)

private theorem sort_unique {n : ℕ} (g : Fin n → ℝ) {σ τ : Equiv.Perm (Fin n)}
    (hσ : StrictMono (g ∘ σ)) (hτ : StrictMono (g ∘ τ)) : σ = τ := by
  have hg : Function.Injective g := by
    intro a b h
    have := hσ.injective (a₁ := σ.symm a) (a₂ := σ.symm b) (by simpa using h)
    simpa using this
  have hr : Set.range (g ∘ σ) = Set.range (g ∘ τ) := by
    rw [σ.surjective.range_comp, τ.surjective.range_comp]
  have he := (hσ.range_inj_of_wellFoundedLT hτ).mp hr
  exact Equiv.ext fun i => hg (congrFun he i)

private theorem pi_eq_factorial_mul_ordered (ν : Measure ReproductionEvent) [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ, ν {e | e.1 = c} = 0) (n : ℕ) {D : Set (Fin n → ReproductionEvent)}
    (hD : MeasurableSet D)
    (hinv : ∀ (σ : Equiv.Perm (Fin n)) (y : Fin n → ReproductionEvent), y ∘ σ ∈ D ↔ y ∈ D) :
    (Measure.pi fun _ : Fin n => ν) D =
      n.factorial * (Measure.pi fun _ : Fin n => ν) (ordered n ∩ D) := by
  classical
  let O : Equiv.Perm (Fin n) → Set (Fin n → ReproductionEvent) :=
    fun σ => (fun y => y ∘ σ) ⁻¹' ordered n
  have hO (σ : Equiv.Perm (Fin n)) : MeasurableSet (O σ) :=
    (measurable_comp_perm σ) (measurableSet_ordered n)
  have hcover : D ∩ {y | Function.Injective fun i => (y i).1} =
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), D ∩ O σ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hinj⟩
      exact ⟨Tuple.sort _, hy, (Tuple.monotone_sort _).strictMono_of_injective
        (hinj.comp (Tuple.sort _).injective)⟩
    · rintro ⟨σ, hy, hσ⟩
      refine ⟨hy, fun a b h => ?_⟩
      have := hσ.injective (a₁ := σ.symm a) (a₂ := σ.symm b) (by simpa using h)
      simpa using this
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun σ => D ∩ O σ := by
    intro σ _ τ _ hστ
    exact Set.disjoint_left.mpr fun y hy hy' =>
      hστ (sort_unique (fun i => (y i).1) hy.2 hy'.2)
  calc (Measure.pi fun _ : Fin n => ν) D =
        (Measure.pi fun _ : Fin n => ν) (D ∩ {y | Function.Injective fun i => (y i).1}) :=
        (measure_inter_conull (pi_not_injective_null ν hν n)).symm
    _ = ∑ σ, (Measure.pi fun _ : Fin n => ν) (D ∩ O σ) := by
        rw [hcover, measure_biUnion_finset hdisj fun σ _ => hD.inter (hO σ)]
    _ = ∑ _σ : Equiv.Perm (Fin n), (Measure.pi fun _ : Fin n => ν) (ordered n ∩ D) :=
        Finset.sum_congr rfl fun σ _ => by
          have hpre : (fun y => y ∘ σ) ⁻¹' (ordered n ∩ D) = D ∩ O σ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_inter_iff, hinv σ y, O]
            exact and_comm
          rw [← hpre, (measurePreserving_comp_perm ν σ).measure_preimage
            ((measurableSet_ordered n).inter hD).nullMeasurableSet]
    _ = n.factorial * (Measure.pi fun _ : Fin n => ν) (ordered n ∩ D) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]

open MathlibExt.Probability.PoissonPointProcess in
private theorem poissonPointProcess_apply_ordered (ν : Measure ReproductionEvent)
    [IsFiniteMeasure ν] (hν : ∀ c : ℝ, ν {e | e.1 = c} = 0) {B : Set (Measure ReproductionEvent)}
    (hB : MeasurableSet B) :
    poissonPointProcess ν B = ENNReal.ofReal (Real.exp (-ν.real Set.univ)) *
      ∑' n, (Measure.pi fun _ : Fin n => ν) (ordered n ∩ countingMeasure ⁻¹' B) := by
  rw [poissonPointProcess, Measure.sum_apply _ hB, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hinv (σ : Equiv.Perm (Fin n)) (y : Fin n → ReproductionEvent) :
      y ∘ σ ∈ countingMeasure ⁻¹' B ↔ y ∈ countingMeasure ⁻¹' B := by
    have h : countingMeasure (y ∘ σ) = countingMeasure y :=
      Equiv.sum_comp σ (fun i => Measure.dirac (y i))
    simp only [Set.mem_preimage, h]
  rw [smul_apply, Measure.map_apply (measurable_countingMeasure n) hB, smul_eq_mul,
    pi_eq_factorial_mul_ordered ν hν n ((measurable_countingMeasure n) hB) hinv, ← mul_assoc,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr n.factorial_pos), ENNReal.ofReal_natCast,
    ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (ENNReal.natCast_ne_top _)]

open MathlibExt.Probability.PoissonPointProcess in
private theorem one_eq_poisson_mass (ν : Measure ReproductionEvent) [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ, ν {e | e.1 = c} = 0) :
    ENNReal.ofReal (Real.exp (-ν.real Set.univ)) *
      ∑' n, (Measure.pi fun _ : Fin n => ν) (ordered n) = 1 := by
  have h := poissonPointProcess_apply_ordered ν hν MeasurableSet.univ
  simp only [measure_univ, Set.preimage_univ, Set.inter_univ] at h
  exact h.symm

private theorem markedIntensity_time_null (r : ℝ) (p : Measure ℕ) (F : ℝ → ℝ → ℝ) (T s c : ℝ) :
    markedIntensity r p F T s {e | e.1 = c} = 0 := by
  have he : {e : ReproductionEvent | e.1 = c} = {c} ×ˢ Set.univ := by
    ext e
    simp
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [he, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton c),
    measure_mono_null Set.inter_subset_left (measure_singleton c), zero_mul]

private theorem deriv_pgfFlow_eq (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p] (hr : 0 < r)
    {T : ℝ} (hT : 0 ≤ T) (hfinite : ∀ᵐ u ∂noiseLaw r p, (bornBy T u).Finite) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (deriv (pgfFlow r p T) s) = ENNReal.ofReal (Real.exp (-(r * T))) *
      ∑' n, (Measure.pi fun _ : Fin n => markedIntensity r p (pgfFlow r p) T s) (ordered n) := by
  have := isProbabilityMeasure_noiseLaw r p hr
  obtain ⟨hint, hderiv⟩ := pgf_hasDerivAt (μ := noiseLaw r p) (measurable_population_at T) hs
  rw [hderiv.deriv, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le _))]
  have h := lintegral_weighted_lineages r p hr hs hT hfinite (C := Set.univ) MeasurableSet.univ
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.preimage_univ, Set.inter_univ] at h
  rw [← h]
  refine lintegral_congr fun u => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
  rfl

/-- Cheek–Johnston's uniform ancestral lineage law for a continuous-time
Bienaymé–Galton–Watson tree started from one individual, with independent rate-`r` lifetimes
and offspring distribution `p`. The hypothesis `hfinite` makes explicit that the genealogy
has finitely many births through the observation time, as required for a finite population
and a uniform terminal sample. No criticality or finite offspring-mean assumption is imposed.

Condition on survival at `T` and uniformly choose an extant vertex. Its ordered events have
the joint density `exp(-r*T)/(1-F_T(0)) * ∫₀¹ ∏ᵢ r*ℓᵢ*p_ℓᵢ*F_(T-tᵢ)(s)^(ℓᵢ-1) ds`.
Equivalently, mix the marked Poisson law with intensity `markedIntensity` against the
probability density `F_T'(s)/(1-F_T(0))`. Restrictions to distinct positive offspring sizes
are independent Poisson processes. Size-zero events are absent. The open time and mixing
intervals specify the same laws as the closed intervals, since their endpoints have zero mass.
The measurability, positive survival and finite intensities needed by these laws are conclusions.

David Cheek and Samuel G. G. Johnston, "Ancestral reproductive bias in branching processes",
Journal of Mathematical Biology 86 (2023), 70, Theorems 2.1–2.2,
https://doi.org/10.1007/s00285-023-01907-7; preprint arXiv:2205.13875,
https://doi.org/10.48550/arXiv.2205.13875. -/
public theorem uniform_ancestral_lineage_law
    (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p] (T : ℝ)
    (hr : 0 < r) (hT : 0 ≤ T)
    (hfinite : ∀ᵐ u ∂noiseLaw r p, (bornBy T u).Finite) :
    let P := noiseLaw r p
    let F := fun t => MathlibExt.Probability.pgf (population t) P
    let H := (cond P {u | 1 ≤ population T u}).bind (uniformLineageLaw T)
    Measurable (uniformLineageLaw T) ∧
    (∀ t ∈ Set.Icc 0 T, Measurable (population t)) ∧
    (∀ᵐ u ∂P, population 0 u = 1) ∧
    0 < 1 - F T 0 ∧
    P.real {u | 1 ≤ population T u} = 1 - F T 0 ∧
    IsProbabilityMeasure H ∧
    IsProbabilityMeasure (mixingLaw F T) ∧
    (∀ s ∈ Set.Ioo 0 1, DifferentiableAt ℝ (F T) s ∧ 0 < deriv (F T) s) ∧
    (∀ (j : ℕ) (sizes : Fin j → ℕ), (∀ i, 1 ≤ sizes i) →
      Measure.map (fun h : Lineage => fun i : Fin j => (eventAt h i.val).1)
        (H.restrict {h | h.1 = j ∧ ∀ i : Fin j, (eventAt h i.val).2 = sizes i}) =
      jointTimeLaw r p F T j sizes) ∧
    H {h | ∃ i : Fin h.1, (h.2 i).2 = 0} = 0 ∧
    ∃ Q : ℝ → Measure (Measure ReproductionEvent), Measurable Q ∧
      (∀ s ∈ Set.Ioo 0 1,
        ∃ hi : IsFiniteMeasure (markedIntensity r p F T s),
          letI := hi
          Q s = MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
            (markedIntensity r p F T s) ∧
          ∀ (m : ℕ) (sizes : Fin m → ℕ), Function.Injective sizes →
            (∀ i, 1 ≤ sizes i) →
            Measure.map (fun η : Measure ReproductionEvent => fun i : Fin m =>
              η.restrict {e | e.2 = sizes i}) (Q s) =
            Measure.pi (fun i : Fin m =>
              MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
                ((markedIntensity r p F T s).restrict {e | e.2 = sizes i}))) ∧
      Measure.map (fun h : Lineage =>
        MathlibExt.Probability.PoissonPointProcess.countingMeasure h.2) H =
        (mixingLaw F T).bind Q
    := by
  have := isProbabilityMeasure_noiseLaw r p hr
  dsimp only
  have hsurv := survival_real_eq r p T
  have hone : 0 < (noiseLaw r p).real {u | population T u = 1} :=
    (Real.exp_pos _).trans_le (pop_one_lower_bound r p T hr hT)
  have hpos : 0 < (noiseLaw r p).real {u | 1 ≤ population T u} :=
    hone.trans_le (measureReal_mono fun _ hu => hu.ge)
  refine ⟨measurable_uniformLineageLaw T, fun t _ => measurable_population_at t, ?_,
    hsurv ▸ hpos, hsurv, isProbabilityMeasure_conditioned_uniform r p T hpos,
    isProbabilityMeasure_pgf_mixing (measurable_population_at T) T _ rfl (hsurv ▸ hpos),
    fun s hs => pgf_deriv_pos (measurable_population_at T) hone hs, ?_,
    conditioned_uniform_no_zero_mark r p T, ?_⟩
  · filter_upwards [ae_lifetime_pos r p hr] with u hu
    exact population_eq_one_of_root_alive hu le_rfl (hu [])
  · intro j sizes _
    exact uniform_lineage_joint_law r p T hr hT hfinite j sizes
  · let μ := lineagePoissonKernel r p T
    have hfin := isFiniteMeasure_lineagePoissonKernel r p T hr hT
    refine ⟨fun s => @MathlibExt.Probability.PoissonPointProcess.poissonPointProcess _ _ (μ s)
      (hfin s), measurable_poissonPointProcess μ (measurable_lineagePoissonKernel r p T) hfin,
      ?_, ?_⟩
    · intro s hs
      have hi := isFiniteMeasure_markedIntensity r p T hr hT hs
      refine ⟨hi, ?_, ?_⟩
      · simp only [μ, lineagePoissonKernel, ite_eq_left hs]
      · intro m sizes hinj _
        simp only [μ, lineagePoissonKernel, ite_eq_left hs]
        apply MathlibExt.Probability.PoissonPointProcess.map_restrict_pi
        · intro i
          exact measurable_snd (measurableSet_singleton (sizes i))
        · intro i j hij
          refine Set.disjoint_left.mpr fun e hi' hj' => hij (hinj ?_)
          exact hi'.symm.trans hj'
    · ext B hB
      have hpp := measurable_poissonPointProcess μ (measurable_lineagePoissonKernel r p T) hfin
      have hd : 0 < 1 - pgfFlow r p T 0 := hsurv ▸ hpos
      have hPA : noiseLaw r p {u | 1 ≤ population T u} =
          ENNReal.ofReal (1 - pgfFlow r p T 0) := by
        rw [← ofReal_measureReal (measure_ne_top _ _), hsurv]
      have hinv : (ENNReal.ofReal (1 - pgfFlow r p T 0))⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne'
      have hdens : Measurable fun s => ENNReal.ofReal
          (deriv (MathlibExt.Probability.pgf (population T) (noiseLaw r p)) s /
            (1 - MathlibExt.Probability.pgf (population T) (noiseLaw r p) 0)) :=
        ((measurable_deriv _).div_const _).ennreal_ofReal
      rw [Measure.map_apply measurable_lineageCountingMeasure hB,
        conditioned_uniform_lintegral _ _ (measurable_lineageCountingMeasure hB),
        Measure.bind_apply hB hpp.aemeasurable, mixingLaw,
        lintegral_withDensity_eq_lintegral_mul _ hdens (g := fun s =>
          (@MathlibExt.Probability.PoissonPointProcess.poissonPointProcess _ _ (μ s) (hfin s)) B)
          ((Measure.measurable_coe hB).comp hpp),
        hPA, ← lintegral_const_mul' _ _ hinv]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hker : μ s = markedIntensity r p (pgfFlow r p) T s := by
        simp only [μ, lineagePoissonKernel, ite_eq_left hs]
      have hν : ∀ c : ℝ, μ s {e | e.1 = c} = 0 := fun c => by
        rw [hker]
        exact markedIntensity_time_null r p _ T s c
      have hi := isFiniteMeasure_markedIntensity r p T hr hT hs
      have h1 := one_eq_poisson_mass _ (markedIntensity_time_null r p (pgfFlow r p) T s)
      have hF' := deriv_pgfFlow_eq r p hr hT hfinite hs
      have key : ∀ a b c d e : ℝ≥0∞, c * d = 1 → a * (b * e) = a * (b * d) * (c * e) := by
        intro a b c d e h
        calc a * (b * e) = a * b * (c * d) * e := by rw [h]; ring
          _ = a * (b * d) * (c * e) := by ring
      simp only [Pi.mul_apply]
      rw [lintegral_weighted_lineages r p hr hs hT hfinite (measurable_lineageCountingMeasure hB),
        poissonPointProcess_apply_ordered (μ s) hν hB, hker, ENNReal.ofReal_div_of_pos hd,
        ENNReal.div_eq_inv_mul, hF']
      exact key _ _ _ _ _ h1

end WantedExt.Biology.UniformAncestralLineageWanted
