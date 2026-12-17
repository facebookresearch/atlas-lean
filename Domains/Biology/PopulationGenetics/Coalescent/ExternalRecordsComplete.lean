/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.ExternalRecords
public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Yuan's record process in a recursive Kingman tree: complete proofs

Complete proofs of the five main theorems of Linglong Yuan (*ALEA* 21 (2024), 725–739) for the
recursive Kingman tree construction of
`Domains.Biology.PopulationGenetics.Coalescent.ExternalRecords`:

* `attachment_target_density`: per-edge attachment density $\exp(-\operatorname{exposure}(es, t))$
  for live edges.
* `provisional_lengths_regular`: almost-sure injectivity and suffix-maximum attainment of the
  provisional lengths.
* `lengths_not_markov`: the provisional lengths do not form a (time-inhomogeneous) Markov chain.
* `record_chain_law`: the record process $(R_i, A_i)$ is a homogeneous Markov chain with explicit
  binomial rank-increment and rational arrival-increment survival functions.
* `record_scaling_limit`: finite-dimensional convergence in distribution of the rescaled record
  pairs $(R_{n+1+i}^2 / A_{n+1+i}, A_{n+i} / A_{n+1+i})$ to the stationary Markov chain
  $(\xi_i, \eta_i)$ with $\xi_i = (\xi_{i-1} + X_i) \eta_i$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open MathlibExt.Probability.MarkovChainConstruction
open Domains.Biology.PopulationGenetics.Coalescent.ExternalRecords

namespace WantedExt.Biology.PopulationGenetics.Coalescent.ExternalRecordsWanted

/-! ### Helper lemmas for `treeMeasure` and exponential clocks -/

private lemma expMeasure_pairRate_eq : expMeasure pairRate = expMeasure (1 : ℝ) := by
  rw [pairRate_eq_one]

private instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private lemma lintegral_expMeasure_one {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(expMeasure (1 : ℝ)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * f t := by
  unfold expMeasure gammaMeasure gammaPDF
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    Measure.restrict_congr_set Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  congr 1; funext t
  by_cases ht : 0 ≤ t
  · simp [gammaPDFReal, ht, Real.Gamma_one]
  · simp [gammaPDFReal, ht]

private lemma expMeasure_one_Ici {t : ℝ} (ht : 0 ≤ t) :
    expMeasure (1 : ℝ) (Ici t) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [← lintegral_indicator_one measurableSet_Ici,
    lintegral_expMeasure_one (measurable_one.indicator measurableSet_Ici)]
  have hrew : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * (Ici t).indicator 1 x =
      ∫⁻ x in Ioi t, ENNReal.ofReal (Real.exp (-x)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have hdiff : {x : ℝ | (Ioi (0 : ℝ)).indicator
          (fun y => ENNReal.ofReal (Real.exp (-y)) * (Ici t).indicator 1 y) x ≠
        (Ioi t).indicator (fun y => ENNReal.ofReal (Real.exp (-y))) x} ⊆ {t} := by
      intro x hx
      simp only [mem_ofPred_eq, mem_singleton_iff] at hx ⊢
      by_contra hne
      apply hx
      by_cases hxt : t < x
      · have hx0 : 0 < x := lt_of_le_of_lt ht hxt
        simp [hxt, hx0, hxt.le]
      · have hle : x < t := lt_of_le_of_ne (not_lt.mp hxt) hne
        have hnt : ¬ t ≤ x := not_le.mpr hle
        by_cases hx0 : 0 < x <;> simp [hxt, hx0, hnt]
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null hdiff (by simp)
  rw [hrew]
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi t) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t).congr_fun
      (fun u _ => by simp) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have hval := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) t
  simp only [neg_one_mul] at hval
  rw [hval]
  congr 1; ring

private lemma expMeasure_one_Ioi {t : ℝ} (ht : 0 ≤ t) :
    expMeasure (1 : ℝ) (Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  have hsing : expMeasure (1 : ℝ) {t} = 0 := by
    unfold expMeasure gammaMeasure
    rw [withDensity_apply _ (MeasurableSet.singleton t),
      Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]
  have heq : Ioi t = Ici t \ {t} := by ext x; simp [lt_iff_le_and_ne]
  rw [heq, measure_sdiff (singleton_subset_iff.mpr (show t ∈ Ici t from le_rfl))
    (MeasurableSet.singleton t).nullMeasurableSet (by simp [hsing]), hsing, tsub_zero,
    expMeasure_one_Ici ht]

private lemma ae_clock_pos (ij : ℕ × ℕ) : ∀ᵐ ω ∂treeMeasure, 0 < ω ij := by
  have hmap : treeMeasure.map (fun ω : Clocks => ω ij) = expMeasure (1 : ℝ) := by
    unfold treeMeasure
    rw [Measure.infinitePi_map_eval, expMeasure_pairRate_eq]
  have hmeas : MeasurableSet {x : ℝ | ¬ 0 < x} :=
    (measurableSet_lt measurable_const measurable_id).compl
  rw [ae_iff]
  change treeMeasure ((fun ω : Clocks => ω ij) ⁻¹' {x | ¬ 0 < x}) = 0
  rw [← Measure.map_apply (measurable_pi_apply ij) hmeas, hmap]
  unfold expMeasure gammaMeasure gammaPDF
  rw [withDensity_apply _ hmeas]
  have hset : ({x : ℝ | ¬ 0 < x} : Set ℝ) = Iic 0 := by ext x; simp
  rw [hset, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  have hzero : ∀ᵐ x ∂(volume.restrict (Iio (0 : ℝ))),
      ENNReal.ofReal (gammaPDFReal 1 1 x) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hnx : ¬ (0 : ℝ) ≤ x := not_le.mpr hx
    simp [gammaPDFReal, hnx]
  rw [lintegral_congr_ae hzero, lintegral_zero]

private lemma ae_clock_ne (ij₁ ij₂ : ℕ × ℕ) (hne : ij₁ ≠ ij₂) :
    ∀ᵐ ω ∂treeMeasure, ω ij₁ ≠ ω ij₂ := by
  have hmap : treeMeasure.map (fun ω : Clocks => (ω ij₁, ω ij₂)) =
      (expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ)) := by
    unfold treeMeasure
    have := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ × ℕ => expMeasure pairRate) hne
    simpa only [expMeasure_pairRate_eq] using this
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  rw [ae_iff]
  have hset : {ω : Clocks | ¬ ω ij₁ ≠ ω ij₂} =
      (fun ω : Clocks => (ω ij₁, ω ij₂)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
    ext ω; simp
  rw [hset, ← Measure.map_apply ((measurable_pi_apply ij₁).prodMk (measurable_pi_apply ij₂)) hdiag,
    hmap, Measure.prod_apply hdiag]
  have hzero : ∀ x : ℝ,
      expMeasure (1 : ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [hpre]
    unfold expMeasure gammaMeasure
    rw [withDensity_apply _ (MeasurableSet.singleton x),
      Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]
  simp_rw [hzero]; simp

private lemma ae_clock_ne_const (ij : ℕ × ℕ) (c : ℝ) : ∀ᵐ ω ∂treeMeasure, ω ij ≠ c := by
  have hmap : treeMeasure.map (fun ω : Clocks => ω ij) = expMeasure (1 : ℝ) := by
    unfold treeMeasure
    rw [Measure.infinitePi_map_eval, expMeasure_pairRate_eq]
  rw [ae_iff]
  have hset : {ω : Clocks | ¬ ω ij ≠ c} = (fun ω : Clocks => ω ij) ⁻¹' {c} := by ext ω; simp
  rw [hset, ← Measure.map_apply (measurable_pi_apply ij) (MeasurableSet.singleton c), hmap]
  unfold expMeasure gammaMeasure
  rw [withDensity_apply _ (MeasurableSet.singleton c),
    Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]

private lemma measurable_chooseEdge (es : List (ℕ × ℝ)) (n : ℕ) :
    Measurable fun ω : Clocks => chooseEdge (fun k => ω (n, k)) es := by
  induction es with
  | nil =>
    exact measurable_const.prodMk (measurable_pi_apply (n, 1))
  | cons e es ih =>
    have hcond : MeasurableSet {ω : Clocks |
        ω (n, e.1) < e.2 ∧ ω (n, e.1) < (chooseEdge (fun k => ω (n, k)) es).2} :=
      (measurableSet_lt (measurable_pi_apply (n, e.1)) measurable_const).inter
        (measurableSet_lt (measurable_pi_apply (n, e.1)) (measurable_snd.comp ih))
    exact Measurable.ite hcond (measurable_const.prodMk (measurable_pi_apply (n, e.1))) ih

private lemma chooseEdge_fst_mem (clock : ℕ → ℝ) (es : List (ℕ × ℝ)) :
    (chooseEdge clock es).1 = 1 ∨ ∃ h, ((chooseEdge clock es).1, h) ∈ es := by
  induction es with
  | nil => left; rfl
  | cons e es ih =>
    dsimp only [chooseEdge]
    split_ifs
    · right; exact ⟨e.2, List.mem_cons_self ..⟩
    · rcases ih with h1 | ⟨h, hh⟩
      · left; exact h1
      · right; exact ⟨h, List.mem_cons_of_mem _ hh⟩

private lemma chooseEdge_snd_le_one (clock : ℕ → ℝ) (es : List (ℕ × ℝ)) :
    (chooseEdge clock es).2 ≤ clock 1 := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    dsimp only [chooseEdge]
    split_ifs with hc
    · exact hc.2.le.trans ih
    · exact ih

private lemma chooseEdge_eq_one_iff (clock : ℕ → ℝ) (es : List (ℕ × ℝ))
    (hvalid : ∀ e ∈ es, 2 ≤ e.1 ∧ 0 < e.2)
    (hno_tie : ∀ e ∈ es, clock e.1 ≠ clock 1) :
    (chooseEdge clock es).1 = 1 ↔
      ∀ e ∈ es, min (clock 1) e.2 ≤ clock e.1 := by
  induction es with
  | nil => simp [chooseEdge]
  | cons e es ih =>
    have hv_e := hvalid e (List.mem_cons_self ..)
    have hv_es : ∀ e' ∈ es, 2 ≤ e'.1 ∧ 0 < e'.2 := fun e' he' =>
      hvalid e' (List.mem_cons_of_mem _ he')
    have hnt_e := hno_tie e (List.mem_cons_self ..)
    have hnt_es : ∀ e' ∈ es, clock e'.1 ≠ clock 1 := fun e' he' =>
      hno_tie e' (List.mem_cons_of_mem _ he')
    have ih' := ih hv_es hnt_es
    simp only [chooseEdge, List.mem_cons, forall_eq_or_imp]
    split_ifs with hc
    · constructor
      · intro h1; omega
      · rintro ⟨he, hes⟩
        have h1 : (chooseEdge clock es).1 = 1 := ih'.2 hes
        have hval : (chooseEdge clock es).2 = clock 1 :=
          le_antisymm (chooseEdge_snd_le_one clock es)
            ((le_chooseEdge_iff clock es (clock 1)).2 ⟨le_rfl, hes⟩)
        rw [hval] at hc
        have : min (clock 1) e.2 < clock e.1 ∨ min (clock 1) e.2 = clock e.1 :=
          lt_or_eq_of_le he
        have : clock e.1 < min (clock 1) e.2 := lt_min hc.2 hc.1
        linarith
    · constructor
      · intro h1
        have hes := ih'.1 h1
        have hval : (chooseEdge clock es).2 = clock 1 :=
          le_antisymm (chooseEdge_snd_le_one clock es)
            ((le_chooseEdge_iff clock es (clock 1)).2 ⟨le_rfl, hes⟩)
        rw [hval] at hc
        refine ⟨?_, hes⟩
        by_contra hlt
        push Not at hlt
        exact hc ⟨(min_le_right _ _).trans_lt' hlt, (min_le_left _ _).trans_lt' hlt⟩
      · rintro ⟨_, hes⟩
        exact ih'.2 hes

private lemma chooseEdge_snd_of_fst_eq (clock : ℕ → ℝ) (es : List (ℕ × ℝ)) :
    (chooseEdge clock es).2 = clock (chooseEdge clock es).1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    dsimp only [chooseEdge]
    split_ifs
    · rfl
    · exact ih

private lemma chooseEdge_eq_mem_iff (clock : ℕ → ℝ) (es : List (ℕ × ℝ))
    (hlabels : (es.map Prod.fst).Nodup) (hvalid : ∀ e ∈ es, 2 ≤ e.1 ∧ 0 < e.2)
    {j : ℕ} {h : ℝ} (hmem : (j, h) ∈ es)
    (hno_tie : ∀ e ∈ es, e.1 ≠ j → clock e.1 ≠ clock j)
    (hno_tie1 : clock 1 ≠ clock j) :
    (chooseEdge clock es).1 = j ↔
      clock j < h ∧ clock j ≤ clock 1 ∧
        ∀ e ∈ es, e.1 ≠ j → min (clock j) e.2 ≤ clock e.1 := by
  induction es with
  | nil => simp at hmem
  | cons e es ih =>
    have hnd : e.1 ∉ es.map Prod.fst ∧ (es.map Prod.fst).Nodup := by
      simpa using hlabels
    have hv_es : ∀ e' ∈ es, 2 ≤ e'.1 ∧ 0 < e'.2 := fun e' he' =>
      hvalid e' (List.mem_cons_of_mem _ he')
    rcases List.mem_cons.mp hmem with rfl | hmem_es
    · -- `(j, h)` is the head of `es`
      have hne_es : ∀ e' ∈ es, e'.1 ≠ j := fun e' he' hEq =>
        hnd.1 (List.mem_map.mpr ⟨e', he', hEq⟩)
      have hnot_in_es : (chooseEdge clock es).1 ≠ j := by
        rcases chooseEdge_fst_mem clock es with h1 | ⟨h', hh'⟩
        · have := (hvalid (j, h) (List.mem_cons_self ..)).1; omega
        · exact hne_es ((chooseEdge clock es).1, h') hh'
      simp only [chooseEdge, List.mem_cons, forall_eq_or_imp]
      split_ifs with hc
      · constructor
        · intro _
          have hle : clock j ≤ (chooseEdge clock es).2 := hc.2.le
          have hcond := (le_chooseEdge_iff clock es (clock j)).1 hle
          exact ⟨hc.1, hcond.1, fun hne => absurd rfl hne, fun e' he' _ => hcond.2 e' he'⟩
        · intro _; rfl
      · constructor
        · intro hEq; exact absurd hEq hnot_in_es
        · rintro ⟨hjh, hj1, _, hes⟩
          have hge : clock j ≤ (chooseEdge clock es).2 :=
            (le_chooseEdge_iff clock es (clock j)).2 ⟨hj1, fun e' he' => hes e' he' (hne_es e' he')⟩
          have hne_val : (chooseEdge clock es).2 ≠ clock j := by
            rw [chooseEdge_snd_of_fst_eq]
            rcases chooseEdge_fst_mem clock es with h1 | ⟨h', hh'⟩
            · rw [h1]; exact hno_tie1
            · exact hno_tie ((chooseEdge clock es).1, h')
                (List.mem_cons_of_mem _ hh') (hne_es ((chooseEdge clock es).1, h') hh')
          exact absurd ⟨hjh, lt_of_le_of_ne hge hne_val.symm⟩ hc
    · -- `(j, h)` is in the tail `es`
      have he_ne_j : e.1 ≠ j := fun hEq =>
        hnd.1 (List.mem_map.mpr ⟨(j, h), hmem_es, hEq.symm⟩)
      have ih' := ih hnd.2 hv_es hmem_es
        (fun e' he' hne => hno_tie e' (List.mem_cons_of_mem _ he') hne)
      simp only [chooseEdge, List.mem_cons, forall_eq_or_imp]
      split_ifs with hc
      · constructor
        · intro hEq; exact absurd hEq he_ne_j
        · rintro ⟨hjh, hj1, he_min, hes⟩
          have htail : (chooseEdge clock es).1 = j := ih'.2 ⟨hjh, hj1, hes⟩
          have hval : (chooseEdge clock es).2 = clock j := by
            rw [chooseEdge_snd_of_fst_eq, htail]
          rw [hval] at hc
          have hle := he_min he_ne_j
          have : clock e.1 < min (clock j) e.2 := lt_min hc.2 hc.1
          linarith
      · constructor
        · intro htail
          obtain ⟨hjh, hj1, hes⟩ := ih'.1 htail
          have hval : (chooseEdge clock es).2 = clock j := by
            rw [chooseEdge_snd_of_fst_eq, htail]
          rw [hval] at hc
          refine ⟨hjh, hj1, fun _ => ?_, hes⟩
          by_contra hlt
          push Not at hlt
          exact hc ⟨(min_le_right _ _).trans_lt' hlt, (min_le_left _ _).trans_lt' hlt⟩
        · rintro ⟨hjh, hj1, _, hes⟩
          exact ih'.2 ⟨hjh, hj1, hes⟩

private lemma treeMeasure_map_finset (n : ℕ) (S : Finset ℕ) :
    treeMeasure.map (fun ω : Clocks => fun k : S => ω (n, k.1)) =
      Measure.pi fun _ : S => expMeasure (1 : ℝ) := by
  have hinj : Function.Injective (fun k : S => (n, k.1)) := by
    intro a b h
    exact Subtype.ext (Prod.mk.inj h).2
  unfold treeMeasure
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => expMeasure pairRate)
    hinj
  rw [Measure.infinitePi_eq_pi (μ := fun _ : S => expMeasure pairRate)] at h1
  simpa only [expMeasure_pairRate_eq] using h1

private lemma prod_expMeasure_tail (m : ℕ) (c : Fin m → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (Measure.pi fun _ : Fin m => expMeasure (1 : ℝ)) {x | ∀ i, c i ≤ x i} =
      ENNReal.ofReal (Real.exp (-∑ i, c i)) := by
  have hset : {x : Fin m → ℝ | ∀ i, c i ≤ x i} = Set.univ.pi (fun i => Ici (c i)) := by
    ext x; constructor <;> intro h <;> intro i
    · intro _; exact h i
    · exact h i (Set.mem_univ i)
  rw [hset, Measure.pi_pi]
  simp_rw [fun i => expMeasure_one_Ici (hc i)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

private lemma ae_list_forall {α : Type*} [MeasurableSpace α] {μ : Measure α} {β : Type*}
    (l : List β) {P : β → α → Prop} (h : ∀ b ∈ l, ∀ᵐ ω ∂μ, P b ω) :
    ∀ᵐ ω ∂μ, ∀ b ∈ l, P b ω := by
  induction l with
  | nil => exact ae_of_all _ fun _ _ hb => absurd hb (List.not_mem_nil)
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    filter_upwards [ha, hl] with ω hωa hωl b hb
    rcases List.mem_cons.mp hb with rfl | hbl
    · exact hωa
    · exact hωl b hbl

private lemma list_perm_filter_append_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons x).trans List.perm_middle.symm
    · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact ih.cons x

/-! ### Section 1: `attachment_target_density` -/

/-- Fix an older tree whose finite edge labels are distinct and at least $2$, and whose
finite heights are positive. For a fresh row of clocks, the probability of hitting label
$j$ at a time in a measurable set $S$ is the integral over $S$ of its density: at $t\ge 0$
this is $\exp(-\operatorname{exposure}(es,t))$ if the edge is live and zero otherwise.
It is zero for $t<0$. Thus each live target contributes the same density; summing over
live targets, rather than computing an individual target's density, gives the block factor. -/
public theorem attachment_target_density (es : List (ℕ × ℝ)) (n : ℕ)
    (hlabels : (es.map Prod.fst).Nodup) (hvalid : ∀ e ∈ es, 2 ≤ e.1 ∧ 0 < e.2)
    (j : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    let a := fun ω : Clocks => chooseEdge (fun k => ω (n, k)) es
    treeMeasure {ω | (a ω).1 = j ∧ (a ω).2 ∈ s} = ∫⁻ t in s, edgeDensity es j t := by
  intro a
  by_cases hj1 : j = 1
  · subst hj1
    -- Case 1: permanent edge `j = 1`
    have hae : ({ω : Clocks | (a ω).1 = 1 ∧ (a ω).2 ∈ s} : Set Clocks) =ᵐ[treeMeasure]
        {ω : Clocks | ω (n, 1) ∈ s ∧ ∀ e ∈ es, min (ω (n, 1)) e.2 ≤ ω (n, e.1)} := by
      have hnt : ∀ᵐ ω ∂treeMeasure, ∀ e ∈ es, ω (n, e.1) ≠ ω (n, 1) :=
        ae_list_forall es fun e he =>
          ae_clock_ne (n, e.1) (n, 1) (fun hEq => by
            have := (hvalid e he).1
            have : e.1 = 1 := (Prod.mk.inj hEq).2
            omega)
      filter_upwards [hnt] with ω hω
      constructor
      · rintro ⟨h1, hs1⟩
        have hcond := (chooseEdge_eq_one_iff (fun k => ω (n, k)) es hvalid hω).1 h1
        have hsnd : (a ω).2 = ω (n, 1) := by
          dsimp only [a]; rw [chooseEdge_snd_of_fst_eq, h1]
        exact ⟨hsnd ▸ hs1, hcond⟩
      · rintro ⟨hs1, hcond⟩
        have h1 := (chooseEdge_eq_one_iff (fun k => ω (n, k)) es hvalid hω).2 hcond
        have hsnd : (a ω).2 = ω (n, 1) := by
          dsimp only [a]; rw [chooseEdge_snd_of_fst_eq, h1]
        exact ⟨h1, hsnd.symm ▸ hs1⟩
    rw [measure_congr hae]
    let m := es.length
    let f : Clocks → ℝ × (Fin m → ℝ) := fun ω =>
      (ω (n, 1), fun i : Fin m => ω (n, (es.get i).1))
    have hf_meas : Measurable f :=
      (measurable_pi_apply (n, 1)).prodMk
        (Measurable.of_eval fun i : Fin m => measurable_pi_apply (n, (es.get i).1))
    have hmap : treeMeasure.map f =
        (expMeasure (1 : ℝ)).prod (Measure.pi fun _ : Fin m => expMeasure (1 : ℝ)) := by
      let idx : Fin (m + 1) → ℕ × ℕ :=
        Fin.cases (n, 1) (fun i => (n, (es.get i).1))
      have hinj : Function.Injective idx := by
        intro i k hEq
        refine Fin.cases ?_ ?_ i hEq
        · refine Fin.cases (fun _ => rfl) ?_ k
          intro r h1; exfalso
          have h1' : 1 = (es.get r).1 := (Prod.mk.inj h1).2
          have := (hvalid (es.get r) (List.get_mem es r)).1
          omega
        · intro r1
          refine Fin.cases ?_ ?_ k
          · intro h1; exfalso
            have h1' : (es.get r1).1 = 1 := (Prod.mk.inj h1).2
            have := (hvalid (es.get r1) (List.get_mem es r1)).1
            omega
          · intro r2 h1
            have h1' : (es.get r1).1 = (es.get r2).1 := (Prod.mk.inj h1).2
            have hget : (es.map Prod.fst).get (r1.cast (by simp [m])) =
                (es.map Prod.fst).get (r2.cast (by simp [m])) := by
              simpa using h1'
            have hcast := (List.nodup_iff_injective_get.mp hlabels) hget
            exact congrArg Fin.succ (Fin.ext (by simpa using congrArg Fin.val hcast))
      have h1 := Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℕ × ℕ => expMeasure pairRate) hinj
      rw [Measure.infinitePi_eq_pi (μ := fun _ : Fin (m + 1) => expMeasure pairRate)] at h1
      have h2 := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => expMeasure (1 : ℝ)) 0).map_eq
      have hcomp_f : f = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) ∘
          (fun ω s => ω (idx s)) := by
        funext ω; ext1
        · rfl
        · funext i; rfl
      rw [hcomp_f, ← Measure.map_map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).measurable
        (Measurable.of_eval fun s => measurable_pi_apply (idx s))]
      unfold treeMeasure
      rw [h1]
      simpa only [expMeasure_pairRate_eq] using h2
    let S : Set (ℝ × (Fin m → ℝ)) :=
      {p | p.1 ∈ s ∧ ∀ i : Fin m, min p.1 (es.get i).2 ≤ p.2 i}
    have hS : MeasurableSet S := by
      have hEq : S = (Prod.fst ⁻¹' s) ∩ ⋂ i : Fin m,
          {p : ℝ × (Fin m → ℝ) | min p.1 (es.get i).2 ≤ p.2 i} := by
        ext p; simp [S]
      rw [hEq]
      exact (hs.preimage measurable_fst).inter (MeasurableSet.iInter fun i =>
        measurableSet_le (measurable_fst.min measurable_const)
          ((measurable_pi_apply i).comp measurable_snd))
    have hpre : {ω : Clocks | ω (n, 1) ∈ s ∧ ∀ e ∈ es, min (ω (n, 1)) e.2 ≤ ω (n, e.1)} =
        f ⁻¹' S := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, S, f]
      constructor
      · rintro ⟨hs1, hfor⟩
        exact ⟨hs1, fun i => hfor (es.get i) (List.get_mem es i)⟩
      · rintro ⟨hs1, hfor⟩
        refine ⟨hs1, fun e he => ?_⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
        exact hfor i
    rw [hpre, ← Measure.map_apply hf_meas hS, hmap, Measure.prod_apply hS]
    have hmeas_inner : Measurable fun t : ℝ =>
        (Measure.pi fun _ : Fin m => expMeasure (1 : ℝ)) (Prod.mk t ⁻¹' S) := by
      have hm := Measurable.lintegral_prod_right'
        (ν := Measure.pi fun _ : Fin m => expMeasure (1 : ℝ)) (measurable_one.indicator hS)
      convert hm using 1
      funext t
      rw [← lintegral_indicator_one (hS.preimage (measurable_prodMk_left (x := t)))]
      rfl
    rw [lintegral_expMeasure_one hmeas_inner, ← lintegral_indicator hs]
    rw [← lintegral_indicator measurableSet_Ioi]
    have hpt : ∀ t : ℝ, (Ioi (0 : ℝ)).indicator (fun t =>
        ENNReal.ofReal (Real.exp (-t)) *
          (Measure.pi fun _ : Fin m => expMeasure (1 : ℝ)) (Prod.mk t ⁻¹' S)) t =
        s.indicator (edgeDensity es 1) t ∨ t = 0 := by
      intro t
      by_cases ht0 : t = 0
      · exact Or.inr ht0
      · left
        by_cases ht : 0 < t
        · simp only [mem_Ioi, ht, Set.indicator_of_mem]
          by_cases hts : t ∈ s
          · simp only [hts, Set.indicator_of_mem, edgeDensity, IsLive, ht.le, true_or, and_self,
              ↓reduceIte]
            have hslice : Prod.mk t ⁻¹' S =
                {x : Fin m → ℝ | ∀ i : Fin m, min t (es.get i).2 ≤ x i} := by
              ext x; simp [S, hts]
            rw [hslice, prod_expMeasure_tail m (fun i => min t (es.get i).2)
              (fun i => le_min ht.le (hvalid _ (List.get_mem es i)).2.le),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            unfold exposure
            rw [← List.sum_ofFn (f := fun i : Fin m => min t (es.get i).2),
              show List.ofFn (fun i : Fin m => min t (es.get i).2) =
                es.map (fun e => min t e.2) by
                apply List.ext_get (by simp [m])
                intro i h1 h2; simp]
            ring
          · have hslice : Prod.mk t ⁻¹' S = ∅ := by ext x; simp [S, hts]
            simp [hts, hslice]
        · have hnt : ¬ 0 ≤ t := by
            intro hle; exact ht (lt_of_le_of_ne hle (Ne.symm ht0))
          by_cases hts : t ∈ s <;> simp [ht, hts, edgeDensity, hnt]
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht => ?_) (@Real.volume_singleton 0)
    rcases hpt t with heq | h0
    · exact absurd heq ht
    · exact h0
  · -- Case 2: `j ≠ 1`
    by_cases hex : ∃ h, (j, h) ∈ es
    · obtain ⟨h, hmem⟩ := hex
      have hae : ({ω : Clocks | (a ω).1 = j ∧ (a ω).2 ∈ s} : Set Clocks) =ᵐ[treeMeasure]
          {ω : Clocks | ω (n, j) ∈ s ∧ ω (n, j) < h ∧ ω (n, j) ≤ ω (n, 1) ∧
            ∀ e ∈ es, e.1 ≠ j → min (ω (n, j)) e.2 ≤ ω (n, e.1)} := by
        have hnt1 : ∀ᵐ ω ∂treeMeasure, ω (n, 1) ≠ ω (n, j) :=
          ae_clock_ne (n, 1) (n, j) (fun hEq => hj1 (Prod.mk.inj hEq).2.symm)
        have hnt : ∀ᵐ ω ∂treeMeasure, ∀ e ∈ es, e.1 ≠ j → ω (n, e.1) ≠ ω (n, j) :=
          ae_list_forall es fun e _ => by
            by_cases hne : e.1 ≠ j
            · filter_upwards [ae_clock_ne (n, e.1) (n, j)
                (fun hEq => hne (Prod.mk.inj hEq).2)] with ω hω _
              exact hω
            · exact ae_of_all _ fun _ h => absurd h hne
        filter_upwards [hnt1, hnt] with ω hω1 hω
        constructor
        · rintro ⟨hj, hsj⟩
          have hcond :=
            (chooseEdge_eq_mem_iff (fun k => ω (n, k)) es hlabels hvalid hmem hω hω1).1 hj
          have hsnd : (a ω).2 = ω (n, j) := by
            dsimp only [a]; rw [chooseEdge_snd_of_fst_eq, hj]
          exact ⟨hsnd ▸ hsj, hcond⟩
        · rintro ⟨hsj, hcond⟩
          have hj :=
            (chooseEdge_eq_mem_iff (fun k => ω (n, k)) es hlabels hvalid hmem hω hω1).2 hcond
          have hsnd : (a ω).2 = ω (n, j) := by
            dsimp only [a]; rw [chooseEdge_snd_of_fst_eq, hj]
          exact ⟨hj, hsnd.symm ▸ hsj⟩
      rw [measure_congr hae]
      let es' := es.filter (fun e => decide (e.1 ≠ j))
      let m := es'.length
      let f : Clocks → ℝ × (Fin (m + 1) → ℝ) := fun ω =>
        (ω (n, j), fun i : Fin (m + 1) =>
          Fin.cases (ω (n, 1)) (fun r => ω (n, (es'.get r).1)) i)
      have hf_meas : Measurable f :=
        (measurable_pi_apply (n, j)).prodMk
          (Measurable.of_eval fun i : Fin (m + 1) => by
            refine Fin.cases ?_ ?_ i
            · exact measurable_pi_apply (n, 1)
            · intro r; exact measurable_pi_apply (n, (es'.get r).1))
      have hes'_sub : ∀ e ∈ es', e ∈ es ∧ e.1 ≠ j := fun e he => by
        simpa [es'] using he
      have hes'_nodup : (es'.map Prod.fst).Nodup :=
        (List.Sublist.map Prod.fst (List.filter_sublist)).nodup hlabels
      have hmap : treeMeasure.map f =
          (expMeasure (1 : ℝ)).prod (Measure.pi fun _ : Fin (m + 1) => expMeasure (1 : ℝ)) := by
        let idx : Fin (m + 2) → ℕ × ℕ :=
          Fin.cases (n, j) (fun i => Fin.cases (n, 1) (fun r => (n, (es'.get r).1)) i)
        have hinj : Function.Injective idx := by
          intro i k hEq
          refine Fin.cases ?_ ?_ i hEq
          · refine Fin.cases (fun _ => rfl) ?_ k
            intro i2 h1; exfalso
            refine Fin.cases ?_ ?_ i2 h1
            · intro h1'; exact hj1 (Prod.mk.inj h1').2
            · intro r h1'
              exact (hes'_sub _ (List.get_mem es' r)).2 (Prod.mk.inj h1').2.symm
          · intro i1
            refine Fin.cases ?_ ?_ k
            · intro h1; exfalso
              refine Fin.cases ?_ ?_ i1 h1
              · intro h1'; exact hj1 (Prod.mk.inj h1').2.symm
              · intro r h1'
                exact (hes'_sub _ (List.get_mem es' r)).2 (Prod.mk.inj h1').2
            · intro i2 h1
              refine congrArg Fin.succ ?_
              refine Fin.cases ?_ ?_ i1 h1
              · refine Fin.cases (fun _ => rfl) ?_ i2
                intro r h1'; exfalso
                have hle := (hvalid _ (hes'_sub _ (List.get_mem es' r)).1).1
                have hEq2 : 1 = (es'.get r).1 := (Prod.mk.inj h1').2
                omega
              · intro r1
                refine Fin.cases ?_ ?_ i2
                · intro h1'; exfalso
                  have hle := (hvalid _ (hes'_sub _ (List.get_mem es' r1)).1).1
                  have hEq2 : (es'.get r1).1 = 1 := (Prod.mk.inj h1').2
                  omega
                · intro r2 h1'
                  have hEq2 : (es'.get r1).1 = (es'.get r2).1 := (Prod.mk.inj h1').2
                  have hget : (es'.map Prod.fst).get (r1.cast (by simp [m])) =
                      (es'.map Prod.fst).get (r2.cast (by simp [m])) := by
                    simpa using hEq2
                  have hcast := (List.nodup_iff_injective_get.mp hes'_nodup) hget
                  exact congrArg Fin.succ (Fin.ext (by simpa using congrArg Fin.val hcast))
        have h1 := Measure.map_infinitePi_infinitePi_of_inj
          (P := fun _ : ℕ × ℕ => expMeasure pairRate) hinj
        rw [Measure.infinitePi_eq_pi (μ := fun _ : Fin (m + 2) => expMeasure pairRate)] at h1
        have h2 := (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 2) => expMeasure (1 : ℝ)) 0).map_eq
        have hcomp_f : f = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0) ∘
            (fun ω s => ω (idx s)) := by
          funext ω; ext1
          · rfl
          · funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hcomp_f, ← Measure.map_map
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0).measurable
          (Measurable.of_eval fun s => measurable_pi_apply (idx s))]
        unfold treeMeasure
        rw [h1]
        simpa only [expMeasure_pairRate_eq] using h2
      let thr : ℝ → Fin (m + 1) → ℝ := fun t i =>
        Fin.cases t (fun r => min t (es'.get r).2) i
      let S : Set (ℝ × (Fin (m + 1) → ℝ)) :=
        {p | p.1 ∈ s ∧ p.1 < h ∧ ∀ i : Fin (m + 1), thr p.1 i ≤ p.2 i}
      have hS : MeasurableSet S := by
        have hEq : S = (Prod.fst ⁻¹' s) ∩ ({p : ℝ × (Fin (m + 1) → ℝ) | p.1 < h} ∩
            ⋂ i : Fin (m + 1), {p : ℝ × (Fin (m + 1) → ℝ) | thr p.1 i ≤ p.2 i}) := by
          ext p; simp [S]
        rw [hEq]
        refine (hs.preimage measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_const).inter
            (MeasurableSet.iInter fun i => ?_))
        refine Fin.cases ?_ ?_ i
        · exact measurableSet_le measurable_fst ((measurable_pi_apply 0).comp measurable_snd)
        · intro r
          exact measurableSet_le (measurable_fst.min measurable_const)
            ((measurable_pi_apply r.succ).comp measurable_snd)
      have hpre : {ω : Clocks | ω (n, j) ∈ s ∧ ω (n, j) < h ∧ ω (n, j) ≤ ω (n, 1) ∧
            ∀ e ∈ es, e.1 ≠ j → min (ω (n, j)) e.2 ≤ ω (n, e.1)} = f ⁻¹' S := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, S, f, thr]
        constructor
        · rintro ⟨hsj, hjh, hj1, hfor⟩
          refine ⟨hsj, hjh, fun i => ?_⟩
          refine Fin.cases hj1 (fun r => ?_) i
          have hmem' := hes'_sub _ (List.get_mem es' r)
          exact hfor _ hmem'.1 hmem'.2
        · rintro ⟨hsj, hjh, hfor⟩
          refine ⟨hsj, hjh, hfor 0, fun e he hne => ?_⟩
          have he' : e ∈ es' := by simp [es', he, hne]
          obtain ⟨r, rfl⟩ := List.mem_iff_get.mp he'
          exact hfor r.succ
      rw [hpre, ← Measure.map_apply hf_meas hS, hmap, Measure.prod_apply hS]
      have hmeas_inner : Measurable fun t : ℝ =>
          (Measure.pi fun _ : Fin (m + 1) => expMeasure (1 : ℝ)) (Prod.mk t ⁻¹' S) := by
        have hm := Measurable.lintegral_prod_right'
          (ν := Measure.pi fun _ : Fin (m + 1) => expMeasure (1 : ℝ)) (measurable_one.indicator hS)
        convert hm using 1
        funext t
        rw [← lintegral_indicator_one (hS.preimage (measurable_prodMk_left (x := t)))]
        rfl
      rw [lintegral_expMeasure_one hmeas_inner, ← lintegral_indicator hs,
        ← lintegral_indicator measurableSet_Ioi]
      have hsum_es : ∀ t : ℝ, t < h →
          (es.map fun e => min t e.2).sum = t + ∑ r : Fin m, min t (es'.get r).2 := by
        intro t hth
        have hperm : es.Perm ((j, h) :: es') := by
          have hfilt : es.Perm (es.filter (fun e => decide (e.1 = j)) ++
              es.filter (fun e => !decide (e.1 = j))) :=
            list_perm_filter_append_filter_not (fun e => decide (e.1 = j)) es
          have heq1 : es.filter (fun e => decide (e.1 = j)) = [(j, h)] := by
            have hnd_f : ((es.filter (fun e => decide (e.1 = j))).map Prod.fst).Nodup :=
              (List.Sublist.map Prod.fst List.filter_sublist).nodup hlabels
            have hmem_f : (j, h) ∈ es.filter (fun e => decide (e.1 = j)) := by simp [hmem]
            cases hL : es.filter (fun e => decide (e.1 = j)) with
            | nil => rw [hL] at hmem_f; simp at hmem_f
            | cons a l =>
              rw [hL] at hmem_f hnd_f
              have ha_j : a.1 = j := by
                have : a ∈ es.filter (fun e => decide (e.1 = j)) := by rw [hL]; simp
                simpa using (List.mem_filter.mp this).2
              cases l with
              | nil =>
                simp only [List.mem_singleton] at hmem_f
                rw [hmem_f]
              | cons b l' =>
                exfalso
                have hb_j : b.1 = j := by
                  have : b ∈ es.filter (fun e => decide (e.1 = j)) := by rw [hL]; simp
                  simpa using (List.mem_filter.mp this).2
                simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd_f
                exact hnd_f.1 (Or.inl (ha_j.trans hb_j.symm))
          have heq2 : es.filter (fun e => !decide (e.1 = j)) = es' := by
            simp [es']
          rw [heq1, heq2] at hfilt
          exact hfilt
        rw [(hperm.map (fun e => min t e.2)).sum_eq, List.map_cons, List.sum_cons,
          min_eq_left hth.le]
        congr 1
        rw [← List.sum_ofFn (f := fun r : Fin m => min t (es'.get r).2)]
        congr 1
        apply List.ext_get (by simp [m])
        intro i h1 h2; simp
      have hlive_iff : ∀ t : ℝ, IsLive es j t ↔ t < h := fun t => by
        unfold IsLive
        constructor
        · rintro (rfl | ⟨h', hh', hlt⟩)
          · exact absurd rfl hj1
          · have heq : h' = h := by
              obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp hh'
              obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp hmem
              have hf1 : (es.map Prod.fst).get (i1.cast (by simp)) =
                  (es.map Prod.fst).get (i2.cast (by simp)) := by
                have h1' : (es.get i1).1 = j := by rw [hi1]
                have h2' : (es.get i2).1 = j := by rw [hi2]
                simpa [List.get_eq_getElem] using h1'.trans h2'.symm
              have heq_i := (List.nodup_iff_injective_get.mp hlabels) hf1
              have hi_eq : i1 = i2 := Fin.ext (by simpa using congrArg Fin.val heq_i)
              rw [hi_eq] at hi1
              exact (Prod.mk.inj (hi1.symm.trans hi2)).2
            rwa [← heq]
        · intro hlt; exact Or.inr ⟨h, hmem, hlt⟩
      have hpt : ∀ t : ℝ, (Ioi (0 : ℝ)).indicator (fun t =>
          ENNReal.ofReal (Real.exp (-t)) *
            (Measure.pi fun _ : Fin (m + 1) => expMeasure (1 : ℝ)) (Prod.mk t ⁻¹' S)) t =
          s.indicator (edgeDensity es j) t ∨ t = 0 := by
        intro t
        by_cases ht0 : t = 0
        · exact Or.inr ht0
        · left
          by_cases ht : 0 < t
          · simp only [mem_Ioi, ht, Set.indicator_of_mem]
            by_cases hts : t ∈ s
            · by_cases hth : t < h
              · simp only [hts, Set.indicator_of_mem, edgeDensity, hlive_iff, ht.le, hth,
                  and_self, ↓reduceIte]
                have hslice : Prod.mk t ⁻¹' S =
                    {x : Fin (m + 1) → ℝ | ∀ i : Fin (m + 1), thr t i ≤ x i} := by
                  ext x; simp [S, hts, hth]
                rw [hslice, prod_expMeasure_tail (m + 1) (thr t) (fun i => by
                  refine Fin.cases ht.le (fun r => ?_) i
                  exact le_min ht.le (hvalid _ (hes'_sub _ (List.get_mem es' r)).1).2.le),
                  ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
                congr 2
                rw [Fin.sum_univ_succ]
                dsimp only [thr, Fin.cases_zero, Fin.cases_succ, exposure]
                rw [hsum_es t hth]
                ring
              · have hslice : Prod.mk t ⁻¹' S = ∅ := by ext x; simp [S, hth]
                simp [hts, hslice, edgeDensity, hlive_iff, hth]
            · have hslice : Prod.mk t ⁻¹' S = ∅ := by ext x; simp [S, hts]
              simp [hts, hslice]
          · have hnt : ¬ 0 ≤ t := by
              intro hle; exact ht (lt_of_le_of_ne hle (Ne.symm ht0))
            by_cases hts : t ∈ s <;> simp [ht, hts, edgeDensity, hnt]
      refine lintegral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht => ?_) (@Real.volume_singleton 0)
      rcases hpt t with heq | h0
      · exact absurd heq ht
      · exact h0
    · -- Case 3: `j ≠ 1` and `∀ h, (j, h) ∉ es`
      have hempty : {ω : Clocks | (a ω).1 = j ∧ (a ω).2 ∈ s} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hj _
        rcases chooseEdge_fst_mem (fun k => ω (n, k)) es with h1 | ⟨h, hh⟩
        · exact hj1 (hj.symm.trans h1)
        · exact hex ⟨h, hj ▸ hh⟩
      have hzero : ∀ t : ℝ, edgeDensity es j t = 0 := fun t => by
        have hnl : ¬ IsLive es j t := by
          rintro (h1 | ⟨h, hh, _⟩)
          · exact hj1 h1
          · exact hex ⟨h, hh⟩
        simp [edgeDensity, hnl]
      simp [hempty, hzero]

/-! ### Section 2: `lengths_not_markov` -/

private lemma attachment_zero_eq (ω : Clocks) : (attachment ω 0).2 = ω (2, 1) := rfl

private lemma attachment_one_eq (ω : Clocks) :
    (attachment ω 1).2 =
      if ω (3, 2) < ω (2, 1) ∧ ω (3, 2) < ω (3, 1) then ω (3, 2) else ω (3, 1) := by
  simp only [attachment, olderEdges, chooseEdge]
  split_ifs with h <;> simp [h]

private lemma attachment_two_eq (ω : Clocks) :
    (attachment ω 2).2 =
      (chooseEdge (fun k => ω (4, k)) [(3, (attachment ω 1).2), (2, (attachment ω 0).2)]).2 := rfl

private lemma measurable_chooseEdge_olderEdges (r : ℕ) :
    ∀ m, (∀ k < m, Measurable fun ω : Clocks => (attachment ω k).2) →
      Measurable fun ω : Clocks => chooseEdge (fun k => ω (r, k)) (olderEdges ω m)
  | 0, _ => measurable_const.prodMk (measurable_pi_apply (r, 1))
  | m + 1, hm => by
    have hprev : Measurable fun ω : Clocks => chooseEdge (fun k => ω (r, k)) (olderEdges ω m) :=
      measurable_chooseEdge_olderEdges r m (fun k hk => hm k (Nat.lt_succ_of_lt hk))
    have hc : Measurable fun ω : Clocks => ω (r, m + 2) := measurable_pi_apply (r, m + 2)
    have hcond : MeasurableSet {ω : Clocks |
        ω (r, m + 2) < (attachment ω m).2 ∧
        ω (r, m + 2) < (chooseEdge (fun k => ω (r, k)) (olderEdges ω m)).2} :=
      (measurableSet_lt hc (hm m (Nat.lt_succ_self m))).inter
        (measurableSet_lt hc (measurable_snd.comp hprev))
    exact Measurable.ite hcond (measurable_const.prodMk hc) hprev

private lemma measurable_attachment (n : ℕ) :
    Measurable fun ω : Clocks => attachment ω n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact measurable_chooseEdge_olderEdges (n + 2) n (fun k hk => measurable_snd.comp (ih k hk))

private lemma measurable_attachment_snd (n : ℕ) :
    Measurable fun ω : Clocks => (attachment ω n).2 :=
  measurable_snd.comp (measurable_attachment n)

private lemma measurable_attachment_path :
    Measurable fun (ω : Clocks) (n : ℕ) => (attachment ω n).2 :=
  Measurable.of_eval measurable_attachment_snd

private lemma treeMeasure_split_row (r : ℕ) :
    treeMeasure.map (fun ω : Clocks =>
        (fun p : {q : ℕ × ℕ // q.1 ≠ r} => ω p.1, fun k : ℕ => ω (r, k))) =
      (Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} => expMeasure (1 : ℝ)).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) := by
  let e : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ ≃ ℕ × ℕ :=
    { toFun := Sum.elim Subtype.val (fun k => (r, k))
      invFun := fun q => if h : q.1 = r then Sum.inr q.2 else Sum.inl ⟨q, h⟩
      left_inv := fun s => by
        rcases s with ⟨⟨a, b⟩, h⟩ | k
        · simp [h]
        · simp
      right_inv := fun ⟨a, b⟩ => by
        by_cases h : a = r
        · subst h; simp
        · simp [h] }
  have h1 : treeMeasure.map (fun ω s => ω (e s)) =
      Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ => expMeasure (1 : ℝ) := by
    unfold treeMeasure
    have := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ × ℕ => expMeasure pairRate) e.injective
    simpa only [expMeasure_pairRate_eq] using this
  let sumSplit : Bool → Type := fun b => if b then {q : ℕ × ℕ // q.1 ≠ r} else ℕ
  let e1 : (b : Bool) × sumSplit b ≃ {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ :=
    { toFun := fun s => match s with
        | ⟨true, x⟩ => Sum.inl x
        | ⟨false, y⟩ => Sum.inr y
      invFun := fun s => match s with
        | Sum.inl x => ⟨true, x⟩
        | Sum.inr y => ⟨false, y⟩
      left_inv := fun s => by rcases s with ⟨true | false, _⟩ <;> rfl
      right_inv := fun s => by rcases s with _ | _ <;> rfl }
  have h_e1 : (Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ => expMeasure (1 : ℝ)).map
      (fun f p => f (e1 p)) =
      Measure.infinitePi fun _ : (b : Bool) × sumSplit b => expMeasure (1 : ℝ) :=
    Measure.map_infinitePi_infinitePi_of_inj e1.injective
  have h_cur := Measure.infinitePi_map_piCurry
    (μ := fun (b : Bool) (_ : sumSplit b) => expMeasure (1 : ℝ))
  have h_ev : (Measure.infinitePi fun b : Bool =>
      Measure.infinitePi (fun _ : sumSplit b => expMeasure (1 : ℝ))).map
      (fun g => ((g true : {q : ℕ × ℕ // q.1 ≠ r} → ℝ), (g false : ℕ → ℝ))) =
      (Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} => expMeasure (1 : ℝ)).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) :=
    Measure.infinitePi_map_eval_prod
      (P := fun b : Bool => Measure.infinitePi fun _ : sumSplit b => expMeasure (1 : ℝ))
      (i := true) (j := false) (by decide)
  have hm1 : Measurable (fun f : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ → ℝ => fun s => f (e1 s)) :=
    Measurable.of_eval fun s => measurable_pi_apply (e1 s)
  have hm2 : Measurable (MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit b) => ℝ)) :=
    (MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit b) => ℝ)).measurable
  have hm3 : Measurable (fun g : ∀ b : Bool, sumSplit b → ℝ =>
      ((g true : {q : ℕ × ℕ // q.1 ≠ r} → ℝ), (g false : ℕ → ℝ))) :=
    (measurable_pi_apply true).prodMk (measurable_pi_apply false)
  have h2 : (Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ => expMeasure (1 : ℝ)).map
      (fun f => (fun a => f (.inl a), fun b => f (.inr b))) =
      (Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} => expMeasure (1 : ℝ)).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) := by
    have hcomp : (fun f : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ → ℝ =>
          (fun a => f (.inl a), fun b => f (.inr b))) =
        (fun g : ∀ b : Bool, sumSplit b → ℝ =>
          ((g true : {q : ℕ × ℕ // q.1 ≠ r} → ℝ), (g false : ℕ → ℝ))) ∘
        ((MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit b) => ℝ)) ∘
          (fun f s => f (e1 s))) := by
      funext f; rfl
    have h12 : (Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ => expMeasure (1 : ℝ)).map
        ((MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit b) => ℝ)) ∘
          (fun f s => f (e1 s))) =
        Measure.infinitePi fun b : Bool =>
          Measure.infinitePi (fun _ : sumSplit b => expMeasure (1 : ℝ)) := by
      rw [← Measure.map_map hm2 hm1, h_e1, h_cur]
    have h123 : (Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ => expMeasure (1 : ℝ)).map
        ((fun g : ∀ b : Bool, sumSplit b → ℝ =>
          ((g true : {q : ℕ × ℕ // q.1 ≠ r} → ℝ), (g false : ℕ → ℝ))) ∘
        ((MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit b) => ℝ)) ∘
          (fun f s => f (e1 s)))) =
        (Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ r} => expMeasure (1 : ℝ)).prod
          (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) := by
      rw [← Measure.map_map hm3 (hm2.comp hm1), h12, h_ev]
    exact (congrArg (fun F => (Measure.infinitePi fun _ => expMeasure (1 : ℝ)).map F) hcomp).trans
      h123
  have hcomp_all : (fun ω : Clocks =>
        (fun p : {q : ℕ × ℕ // q.1 ≠ r} => ω p.1, fun k : ℕ => ω (r, k))) =
      (fun f : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ → ℝ =>
        (fun a => f (.inl a), fun b => f (.inr b))) ∘ (fun ω s => ω (e s)) := by
    funext ω; rfl
  have hm_out : Measurable (fun f : {q : ℕ × ℕ // q.1 ≠ r} ⊕ ℕ → ℝ =>
      (fun a => f (Sum.inl a), fun b => f (Sum.inr b))) :=
    (Measurable.of_eval fun a => measurable_pi_apply (Sum.inl a)).prodMk
      (Measurable.of_eval fun b => measurable_pi_apply (Sum.inr b))
  have hm_in : Measurable (fun (ω : Clocks) s => ω (e s)) :=
    Measurable.of_eval fun s => measurable_pi_apply (e s)
  rw [hcomp_all, ← Measure.map_map hm_out hm_in, h1, h2]

private lemma lengths_not_markov_cond_prob (κ : ℕ → Kernel ℝ ℝ) [∀ n, IsMarkovKernel (κ n)]
    (hlaw : HasLaw (fun ω n => (attachment ω n).2)
      (Kernel.trajMeasure (X := fun _ : ℕ => ℝ) (expMeasure 1)
        (fun n => markovLiftKernel (κ n) n)) treeMeasure)
    {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    treeMeasure {ω | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B ∧ (attachment ω 2).2 ∈ C} =
      ∫⁻ ω in {ω | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B},
        κ 1 (attachment ω 1).2 C ∂treeMeasure := by
  let L : Clocks → ℕ → ℝ := fun ω n => (attachment ω n).2
  let μ := Kernel.trajMeasure (X := fun _ : ℕ => ℝ) (expMeasure 1)
    (fun n => markovLiftKernel (κ n) n)
  have hmap : treeMeasure.map L = μ := hlaw.map_eq
  let H : Set ((i : ↥(Finset.Iic (1 : ℕ))) → ℝ) :=
    {h | h ⟨0, by simp⟩ ∈ A ∧ h ⟨1, by simp⟩ ∈ B}
  have hH : MeasurableSet H :=
    (hA.preimage (measurable_pi_apply _)).inter (hB.preimage (measurable_pi_apply _))
  have hcp := @Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (fun _ : ℕ => ℝ) _ (fun n => markovLiftKernel (κ n) n) _ (expMeasure 1) _ 1
  have heval := congrArg (fun m => m (H ×ˢ C)) hcp
  rw [Measure.compProd_apply_prod hH hC,
    Measure.map_apply ((Preorder.measurable_frestrictLe 1).prodMk (measurable_pi_apply 2))
      (hH.prod hC)] at heval
  have hpreL : (fun x : ℕ → ℝ => (Preorder.frestrictLe 1 x, x 2)) ⁻¹' (H ×ˢ C) =
      {x : ℕ → ℝ | x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ C} := by
    ext x; simp [H, and_assoc]
  rw [hpreL] at heval
  have hS3 : MeasurableSet {x : ℕ → ℝ | x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ C} :=
    (hA.preimage (measurable_pi_apply 0)).inter
      ((hB.preimage (measurable_pi_apply 1)).inter (hC.preimage (measurable_pi_apply 2)))
  have hLHS : treeMeasure {ω | L ω 0 ∈ A ∧ L ω 1 ∈ B ∧ L ω 2 ∈ C} =
      μ {x : ℕ → ℝ | x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ C} := by
    rw [← hmap, Measure.map_apply measurable_attachment_path hS3]; rfl
  rw [hLHS, ← heval]
  change ∫⁻ a in H, markovLiftKernel (κ 1) 1 a C ∂(μ.map (Preorder.frestrictLe 1)) = _
  rw [← hmap, Measure.map_map (Preorder.measurable_frestrictLe 1)
    measurable_attachment_path]
  have hmk : ∀ h : ↥(Finset.Iic (1 : ℕ)) → ℝ,
      markovLiftKernel (κ 1) 1 h C = κ 1 (h ⟨1, by simp⟩) C := fun _ => rfl
  simp_rw [hmk]
  rw [setLIntegral_map hH
    (f := fun h : ↥(Finset.Iic (1 : ℕ)) → ℝ => κ 1 (h ⟨1, by simp⟩) C)
    ((Kernel.measurable_coe (κ 1) hC).comp (measurable_pi_apply _))
    ((Preorder.measurable_frestrictLe 1).comp measurable_attachment_path)]
  rfl

private lemma attachment_one_eq_min_of_ge {ω : Clocks} (h0 : (1 / 3 : ℝ) ≤ ω (2, 1)) :
    ((attachment ω 1).2 ∈ Ioo (0 : ℝ) (1 / 4) ↔
      min (ω (3, 1)) (ω (3, 2)) ∈ Ioo (0 : ℝ) (1 / 4)) ∧
    (min (ω (3, 1)) (ω (3, 2)) ∈ Ioo (0 : ℝ) (1 / 4) →
      (attachment ω 1).2 = min (ω (3, 1)) (ω (3, 2))) := by
  have h1 : (attachment ω 1).2 =
      if ω (3, 2) < ω (2, 1) ∧ ω (3, 2) < ω (3, 1) then ω (3, 2) else ω (3, 1) :=
    attachment_one_eq ω
  constructor
  · rw [h1]
    by_cases hlt : ω (3, 2) < ω (3, 1)
    · have hmin : min (ω (3, 1)) (ω (3, 2)) = ω (3, 2) := min_eq_right hlt.le
      rw [hmin]
      by_cases h2 : ω (3, 2) < ω (2, 1)
      · simp [hlt, h2]
      · simp only [hlt, h2, false_and, ↓reduceIte, mem_Ioo]
        constructor
        · rintro ⟨_, hlt4⟩; linarith
        · rintro ⟨_, hlt4⟩; linarith
    · have hmin : min (ω (3, 1)) (ω (3, 2)) = ω (3, 1) := min_eq_left (not_lt.mp hlt)
      simp [hlt, hmin]
  · intro hm
    rw [h1]
    by_cases hlt : ω (3, 2) < ω (3, 1)
    · have hmin : min (ω (3, 1)) (ω (3, 2)) = ω (3, 2) := min_eq_right hlt.le
      rw [hmin] at hm ⊢
      have h2 : ω (3, 2) < ω (2, 1) := by linarith [hm.2]
      simp [hlt, h2]
    · have hmin : min (ω (3, 1)) (ω (3, 2)) = ω (3, 1) := min_eq_left (not_lt.mp hlt)
      simp [hlt, hmin]

private lemma lintegral_row2_row3_factor {A : Set ℝ} (hA : MeasurableSet A)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω : Clocks | ω (2, 1) ∈ A}, g (min (ω (3, 1)) (ω (3, 2))) ∂treeMeasure =
      treeMeasure {ω : Clocks | ω (2, 1) ∈ A} *
        ∫⁻ ω, g (min (ω (3, 1)) (ω (3, 2))) ∂treeMeasure := by
  let idx : Fin 3 → ℕ × ℕ := ![((2 : ℕ), 1), (3, 1), (3, 2)]
  have hinj : Function.Injective idx := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [idx]
  let f : Clocks → ℝ × (ℝ × ℝ) := fun ω => (ω (2, 1), (ω (3, 1), ω (3, 2)))
  have hf : Measurable f :=
    (measurable_pi_apply (2, 1)).prodMk
      ((measurable_pi_apply (3, 1)).prodMk (measurable_pi_apply (3, 2)))
  have hmap : treeMeasure.map f =
      (expMeasure (1 : ℝ)).prod ((expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ))) := by
    have h1 := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ × ℕ => expMeasure pairRate) hinj
    rw [Measure.infinitePi_eq_pi (μ := fun _ : Fin 3 => expMeasure pairRate)] at h1
    let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      { toFun := fun v => (v 0, (v 1, v 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun v => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
        measurable_toFun := (measurable_pi_apply 0).prodMk
          ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
        measurable_invFun := Measurable.of_eval fun i => by
          fin_cases i
          · exact measurable_fst
          · exact measurable_fst.comp measurable_snd
          · exact measurable_snd.comp measurable_snd }
    have hcomp : f = e ∘ (fun ω i => ω (idx i)) := by funext ω; rfl
    rw [hcomp, ← Measure.map_map e.measurable
      (Measurable.of_eval fun i => measurable_pi_apply (idx i))]
    unfold treeMeasure
    rw [h1]
    simp only [expMeasure_pairRate_eq]
    have hfin3 : (Measure.pi fun _ : Fin 3 => expMeasure (1 : ℝ)).map e =
        (expMeasure (1 : ℝ)).prod ((expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ))) := by
      have h1' := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin 3 => expMeasure (1 : ℝ)) 0).map_eq
      have h2' := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin 2 => expMeasure (1 : ℝ)) 0).map_eq
      have h3' := (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1 => expMeasure (1 : ℝ)) 0).map_eq
      have he_eq : (e : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ)) =
          Prod.map id (Prod.map id (fun w : Fin 1 → ℝ => w 0) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) := by
        funext v; rfl
      rw [he_eq, ← Measure.map_map
        (measurable_id.prodMap ((measurable_id.prodMap (measurable_pi_apply 0)).comp
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).measurable))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).measurable, h1',
        ← Measure.map_prod_map _ _ measurable_id
          ((measurable_id.prodMap (measurable_pi_apply 0)).comp
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).measurable),
        Measure.map_id,
        ← Measure.map_map (measurable_id.prodMap (measurable_pi_apply 0))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).measurable, h2',
        ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id, h3']
    exact hfin3
  let ν := (expMeasure (1 : ℝ)).prod (expMeasure (1 : ℝ))
  have hLHS : ∫⁻ ω in {ω : Clocks | ω (2, 1) ∈ A}, g (min (ω (3, 1)) (ω (3, 2))) ∂treeMeasure =
      ∫⁻ p in A ×ˢ (univ : Set (ℝ × ℝ)), g (min p.2.1 p.2.2) ∂((expMeasure 1).prod ν) := by
    rw [← hmap, setLIntegral_map (hA.prod MeasurableSet.univ)
      (f := fun p : ℝ × (ℝ × ℝ) => g (min p.2.1 p.2.2))
      (hg.comp ((measurable_fst.comp measurable_snd).min (measurable_snd.comp measurable_snd))) hf]
    have hpre_eq : ({ω : Clocks | ω (2, 1) ∈ A} : Set Clocks) = f ⁻¹' (A ×ˢ univ) := by
      ext ω; simp [f]
    rw [hpre_eq]
  have hRHS1 : treeMeasure {ω : Clocks | ω (2, 1) ∈ A} = expMeasure 1 A := by
    have hcomp : (fun ω : Clocks => ω (2, 1)) = Prod.fst ∘ f := rfl
    have : treeMeasure.map (fun ω : Clocks => ω (2, 1)) = expMeasure 1 := by
      rw [hcomp, ← Measure.map_map measurable_fst hf, hmap, Measure.map_fst_prod,
        measure_univ, one_smul]
    rw [← this, Measure.map_apply (measurable_pi_apply (2, 1)) hA]; rfl
  have hRHS2 : ∫⁻ ω, g (min (ω (3, 1)) (ω (3, 2))) ∂treeMeasure =
      ∫⁻ q, g (min q.1 q.2) ∂ν := by
    have hcomp : (fun ω : Clocks => (ω (3, 1), ω (3, 2))) = Prod.snd ∘ f := rfl
    have hmap2 : treeMeasure.map (fun ω : Clocks => (ω (3, 1), ω (3, 2))) = ν := by
      rw [hcomp, ← Measure.map_map measurable_snd hf, hmap, Measure.map_snd_prod,
        measure_univ, one_smul]
    rw [← hmap2, lintegral_map (f := fun q : ℝ × ℝ => g (min q.1 q.2))
      (hg.comp (measurable_fst.min measurable_snd))
      ((measurable_pi_apply (3, 1)).prodMk (measurable_pi_apply (3, 2)))]
  rw [hLHS, hRHS1, hRHS2, ← lintegral_indicator (hA.prod MeasurableSet.univ),
    lintegral_prod (f := (A ×ˢ (univ : Set (ℝ × ℝ))).indicator
      (fun p : ℝ × (ℝ × ℝ) => g (min p.2.1 p.2.2)))
      (((hg.comp ((measurable_fst.comp measurable_snd).min
        (measurable_snd.comp measurable_snd))).indicator
          (hA.prod MeasurableSet.univ)).aemeasurable)]
  have hinner : ∀ x : ℝ,
      ∫⁻ q, (A ×ˢ (univ : Set (ℝ × ℝ))).indicator (fun p : ℝ × (ℝ × ℝ) => g (min p.2.1 p.2.2))
        (x, q) ∂ν = A.indicator (fun _ => ∫⁻ q, g (min q.1 q.2) ∂ν) x := by
    intro x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx]
  simp_rw [hinner, lintegral_indicator_const hA]
  ring

private lemma row4_survival_integral {A : Set ℝ} (hA : MeasurableSet A)
    (hA_pos : ∀ x ∈ A, (0 : ℝ) < x)
    {B : Set ℝ} (hB : MeasurableSet B) (hB_pos : ∀ y ∈ B, (0 : ℝ) < y) :
    treeMeasure {ω | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B ∧
        1 ≤ (attachment ω 2).2} =
      ∫⁻ ω in {ω | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B},
        ENNReal.ofReal (Real.exp (-(1 + min 1 (attachment ω 1).2 + min 1 (attachment ω 0).2)))
          ∂treeMeasure := by
  let S : Set (({q : ℕ × ℕ // q.1 ≠ 4} → ℝ) × (ℕ → ℝ)) :=
    {p | p.1 ⟨(2, 1), by decide⟩ ∈ A ∧
      (if p.1 ⟨(3, 2), by decide⟩ < p.1 ⟨(2, 1), by decide⟩ ∧
          p.1 ⟨(3, 2), by decide⟩ < p.1 ⟨(3, 1), by decide⟩
        then p.1 ⟨(3, 2), by decide⟩ else p.1 ⟨(3, 1), by decide⟩) ∈ B ∧
      1 ≤ (chooseEdge p.2
        [(3, if p.1 ⟨(3, 2), by decide⟩ < p.1 ⟨(2, 1), by decide⟩ ∧
              p.1 ⟨(3, 2), by decide⟩ < p.1 ⟨(3, 1), by decide⟩
            then p.1 ⟨(3, 2), by decide⟩ else p.1 ⟨(3, 1), by decide⟩),
         (2, p.1 ⟨(2, 1), by decide⟩)]).2}
  let g1 : ({q : ℕ × ℕ // q.1 ≠ 4} → ℝ) → ℝ := fun u => u ⟨(2, 1), by decide⟩
  let g2 : ({q : ℕ × ℕ // q.1 ≠ 4} → ℝ) → ℝ := fun u =>
    if u ⟨(3, 2), by decide⟩ < u ⟨(2, 1), by decide⟩ ∧
        u ⟨(3, 2), by decide⟩ < u ⟨(3, 1), by decide⟩
      then u ⟨(3, 2), by decide⟩ else u ⟨(3, 1), by decide⟩
  have hg1 : Measurable g1 := measurable_pi_apply _
  have hg2 : Measurable g2 := Measurable.ite
    ((measurableSet_lt (measurable_pi_apply (⟨(3, 2), by decide⟩ : {q : ℕ × ℕ // q.1 ≠ 4}))
        (measurable_pi_apply (⟨(2, 1), by decide⟩ : {q : ℕ × ℕ // q.1 ≠ 4}))).inter
      (measurableSet_lt (measurable_pi_apply (⟨(3, 2), by decide⟩ : {q : ℕ × ℕ // q.1 ≠ 4}))
        (measurable_pi_apply (⟨(3, 1), by decide⟩ : {q : ℕ × ℕ // q.1 ≠ 4}))))
    (measurable_pi_apply _) (measurable_pi_apply _)
  have hce_meas : Measurable fun p : ({q : ℕ × ℕ // q.1 ≠ 4} → ℝ) × (ℕ → ℝ) =>
      (chooseEdge p.2 [(3, g2 p.1), (2, g1 p.1)]).2 := by
    have h1 : Measurable fun p : ({q : ℕ × ℕ // q.1 ≠ 4} → ℝ) × (ℕ → ℝ) =>
        chooseEdge p.2 [(2, g1 p.1)] :=
      Measurable.ite
        ((measurableSet_lt ((measurable_pi_apply 2).comp measurable_snd)
            (hg1.comp measurable_fst)).inter
          (measurableSet_lt ((measurable_pi_apply 2).comp measurable_snd)
            ((measurable_pi_apply 1).comp measurable_snd)))
        (measurable_const.prodMk ((measurable_pi_apply 2).comp measurable_snd))
        (measurable_const.prodMk ((measurable_pi_apply 1).comp measurable_snd))
    exact measurable_snd.comp (Measurable.ite
      ((measurableSet_lt ((measurable_pi_apply 3).comp measurable_snd)
          (hg2.comp measurable_fst)).inter
        (measurableSet_lt ((measurable_pi_apply 3).comp measurable_snd)
          (measurable_snd.comp h1)))
      (measurable_const.prodMk ((measurable_pi_apply 3).comp measurable_snd)) h1)
  have hS : MeasurableSet S :=
    (hA.preimage (hg1.comp measurable_fst)).inter
      ((hB.preimage (hg2.comp measurable_fst)).inter
        (measurableSet_le measurable_const hce_meas))
  let split : Clocks → ({q : ℕ × ℕ // q.1 ≠ 4} → ℝ) × (ℕ → ℝ) := fun ω =>
    (fun p => ω p.1, fun k => ω (4, k))
  have hsplit_meas : Measurable split :=
    (Measurable.of_eval fun p => measurable_pi_apply p.1).prodMk
      (Measurable.of_eval fun k => measurable_pi_apply (4, k))
  have hpre : {ω : Clocks | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B ∧
      1 ≤ (attachment ω 2).2} = split ⁻¹' S := by
    ext ω
    simp [S, split, attachment_zero_eq, attachment_one_eq, attachment_two_eq]
  rw [hpre, ← Measure.map_apply hsplit_meas hS, treeMeasure_split_row 4, Measure.prod_apply hS]
  have hrow_map : treeMeasure.map (fun ω k => ω (4, k)) =
      Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ) := by
    have hcomp : (fun ω : Clocks => fun k => ω (4, k)) = Prod.snd ∘ split := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hsplit_meas, treeMeasure_split_row 4,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hslice : ∀ u : {q : ℕ × ℕ // q.1 ≠ 4} → ℝ,
      (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) (Prod.mk u ⁻¹' S) =
      {u | g1 u ∈ A ∧ g2 u ∈ B}.indicator
        (fun u => ENNReal.ofReal (Real.exp (-(1 + min 1 (g2 u) + min 1 (g1 u))))) u := by
    intro u
    by_cases hu : g1 u ∈ A ∧ g2 u ∈ B
    · rw [Set.indicator_of_mem hu]
      have hsub : Prod.mk u ⁻¹' S =
          {c : ℕ → ℝ | 1 ≤ (chooseEdge c [(3, g2 u), (2, g1 u)]).2} := by
        ext c
        exact ⟨fun h => h.2.2, fun h => ⟨hu.1, hu.2, h⟩⟩
      rw [← hrow_map, Measure.map_apply
        (Measurable.of_eval fun k => measurable_pi_apply (4, k))
        (hS.preimage (measurable_prodMk_left (x := u)))]
      have hpre_u : (fun (ω : Clocks) k => ω (4, k)) ⁻¹' (Prod.mk u ⁻¹' S) =
          {ω : Clocks | 1 ≤ (chooseEdge (fun k => ω (4, k)) [(3, g2 u), (2, g1 u)]).2} := by
        ext ω
        exact ⟨fun h => h.2.2, fun h => ⟨hu.1, hu.2, h⟩⟩
      rw [hpre_u]
      have hsurv := attachment_survival [(3, g2 u), (2, g1 u)] 4 1 zero_le_one
        (by simp)
        (by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨by norm_num, (hB_pos _ hu.2).le⟩
          · exact ⟨by norm_num, (hA_pos _ hu.1).le⟩)
      have hreal : treeMeasure {ω : Clocks |
            1 ≤ (chooseEdge (fun k => ω (4, k)) [(3, g2 u), (2, g1 u)]).2} =
          ENNReal.ofReal (treeMeasure.real {ω : Clocks |
            1 ≤ (chooseEdge (fun k => ω (4, k)) [(3, g2 u), (2, g1 u)]).2}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [hreal, hsurv]
      simp [exposure, add_assoc]
    · have hsub : Prod.mk u ⁻¹' S = ∅ := by
        ext c
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h => hu ⟨h.1, h.2.1⟩
      simp [hu, hsub]
  simp_rw [hslice]
  have hU_meas : MeasurableSet {u : {q : ℕ × ℕ // q.1 ≠ 4} → ℝ | g1 u ∈ A ∧ g2 u ∈ B} :=
    (hA.preimage hg1).inter (hB.preimage hg2)
  rw [lintegral_indicator hU_meas]
  have hfst_map : treeMeasure.map (fun ω (p : {q : ℕ × ℕ // q.1 ≠ 4}) => ω p.1) =
      Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ 4} => expMeasure (1 : ℝ) := by
    have hcomp : (fun ω (p : {q : ℕ × ℕ // q.1 ≠ 4}) => ω p.1) = Prod.fst ∘ split := rfl
    rw [hcomp, ← Measure.map_map measurable_fst hsplit_meas, treeMeasure_split_row 4,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [← hfst_map, setLIntegral_map hU_meas
    (f := fun u : {q : ℕ × ℕ // q.1 ≠ 4} → ℝ =>
      ENNReal.ofReal (Real.exp (-(1 + min 1 (g2 u) + min 1 (g1 u)))))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_const.add (measurable_const.min hg2)).add
        (measurable_const.min hg1)).neg)))
    (Measurable.of_eval fun p => measurable_pi_apply p.1)]
  have hpreU : (fun (ω : Clocks) (p : {q : ℕ × ℕ // q.1 ≠ 4}) => ω p.1) ⁻¹'
        {u | g1 u ∈ A ∧ g2 u ∈ B} =
      {ω : Clocks | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B} := by
    ext ω; simp [g1, g2, attachment_zero_eq, attachment_one_eq]
  rw [hpreU]
  refine setLIntegral_congr_fun
    ((hA.preimage (measurable_attachment_snd 0)).inter (hB.preimage (measurable_attachment_snd 1)))
    (fun ω _ => by simp [g1, g2, attachment_zero_eq, attachment_one_eq])

/-- The provisional lengths themselves are not Markov, even allowing different transition
kernels at different steps: their path law is not generated by last-state kernels. -/
public theorem lengths_not_markov :
    ¬ ∃ (κ : ℕ → Kernel ℝ ℝ) (_ : ∀ n, IsMarkovKernel (κ n)),
      HasLaw (fun ω n => (attachment ω n).2)
        (Kernel.trajMeasure (X := fun _ : ℕ => ℝ) (expMeasure 1)
          (fun n => markovLiftKernel (κ n) n)) treeMeasure := by
  rintro ⟨κ, hκ, hlaw⟩
  let A₁ : Set ℝ := Ici (1 : ℝ)
  let A₂ : Set ℝ := Icc (1 / 3 : ℝ) (1 / 2 : ℝ)
  let B : Set ℝ := Ioo (0 : ℝ) (1 / 4 : ℝ)
  let C : Set ℝ := Ici (1 : ℝ)
  let M : Clocks → ℝ := fun ω => min (ω (3, 1)) (ω (3, 2))
  let I : ℝ≥0∞ := ∫⁻ ω in {ω | M ω ∈ B}, κ 1 (M ω) C ∂treeMeasure
  have hA₁ : MeasurableSet A₁ := measurableSet_Ici
  have hA₂ : MeasurableSet A₂ := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Ioo
  have hC : MeasurableSet C := measurableSet_Ici
  have hM : Measurable M := (measurable_pi_apply (3, 1)).min (measurable_pi_apply (3, 2))
  have hfactor : ∀ {A : Set ℝ}, MeasurableSet A → (∀ x ∈ A, (1 / 3 : ℝ) ≤ x) →
      treeMeasure {ω | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B ∧
          (attachment ω 2).2 ∈ C} =
        treeMeasure {ω | ω (2, 1) ∈ A} * I := by
    intro A hA hAge
    rw [lengths_not_markov_cond_prob κ hlaw hA hB hC]
    have hset : {ω : Clocks | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B} =
        {ω : Clocks | ω (2, 1) ∈ A ∧ M ω ∈ B} := by
      ext ω
      simp only [mem_ofPred_eq, attachment_zero_eq]
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h0, (attachment_one_eq_min_of_ge (hAge _ h0)).1.mp h1⟩
      · rintro ⟨h0, h1⟩; exact ⟨h0, (attachment_one_eq_min_of_ge (hAge _ h0)).1.mpr h1⟩
    rw [hset]
    have hS_AB : MeasurableSet {ω : Clocks | ω (2, 1) ∈ A ∧ M ω ∈ B} :=
      (hA.preimage (measurable_pi_apply (2, 1))).inter (hB.preimage hM)
    have hS_A : MeasurableSet {ω : Clocks | ω (2, 1) ∈ A} :=
      hA.preimage (measurable_pi_apply (2, 1))
    have hS_B : MeasurableSet {ω : Clocks | M ω ∈ B} := hB.preimage hM
    have hcongr : ∫⁻ ω in {ω : Clocks | ω (2, 1) ∈ A ∧ M ω ∈ B},
          κ 1 (attachment ω 1).2 C ∂treeMeasure =
        ∫⁻ ω in {ω : Clocks | ω (2, 1) ∈ A ∧ M ω ∈ B}, κ 1 (M ω) C ∂treeMeasure := by
      refine setLIntegral_congr_fun hS_AB (fun ω ⟨h0, h1⟩ => ?_)
      rw [(attachment_one_eq_min_of_ge (hAge _ h0)).2 h1]
    rw [hcongr]
    have hind : ∫⁻ ω in {ω : Clocks | ω (2, 1) ∈ A ∧ M ω ∈ B}, κ 1 (M ω) C ∂treeMeasure =
        ∫⁻ ω in {ω : Clocks | ω (2, 1) ∈ A},
          B.indicator (fun t => κ 1 t C) (M ω) ∂treeMeasure := by
      rw [← lintegral_indicator hS_AB, ← lintegral_indicator hS_A]
      congr 1; funext ω
      by_cases h0 : ω (2, 1) ∈ A <;> by_cases h1 : M ω ∈ B <;> simp [h0, h1]
    rw [hind, lintegral_row2_row3_factor hA ((Kernel.measurable_coe (κ 1) hC).indicator hB)]
    congr 1
    dsimp only [I]
    rw [← lintegral_indicator hS_B]
    rfl
  have hmeas_factor : ∀ {A : Set ℝ}, MeasurableSet A → (∀ x ∈ A, (1 / 3 : ℝ) ≤ x) →
      treeMeasure {ω | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B} =
        treeMeasure {ω | ω (2, 1) ∈ A} * treeMeasure {ω | M ω ∈ B} := by
    intro A hA hAge
    have hS_AB : MeasurableSet {ω : Clocks | ω (2, 1) ∈ A ∧ M ω ∈ B} :=
      (hA.preimage (measurable_pi_apply (2, 1))).inter (hB.preimage hM)
    have hS_A : MeasurableSet {ω : Clocks | ω (2, 1) ∈ A} :=
      hA.preimage (measurable_pi_apply (2, 1))
    have hS_B : MeasurableSet {ω : Clocks | M ω ∈ B} := hB.preimage hM
    have hset : {ω : Clocks | (attachment ω 0).2 ∈ A ∧ (attachment ω 1).2 ∈ B} =
        {ω : Clocks | ω (2, 1) ∈ A ∧ M ω ∈ B} := by
      ext ω
      simp only [mem_ofPred_eq, attachment_zero_eq]
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h0, (attachment_one_eq_min_of_ge (hAge _ h0)).1.mp h1⟩
      · rintro ⟨h0, h1⟩; exact ⟨h0, (attachment_one_eq_min_of_ge (hAge _ h0)).1.mpr h1⟩
    rw [hset]
    have h1 := lintegral_row2_row3_factor hA (measurable_const (a := (1 : ℝ≥0∞)).indicator hB)
    have hLHS : ∫⁻ ω in {ω : Clocks | ω (2, 1) ∈ A}, B.indicator (fun _ => (1 : ℝ≥0∞)) (M ω)
        ∂treeMeasure = treeMeasure {ω : Clocks | ω (2, 1) ∈ A ∧ M ω ∈ B} := by
      rw [← lintegral_indicator hS_A, ← lintegral_indicator_one hS_AB]
      congr 1; funext ω
      by_cases h0 : ω (2, 1) ∈ A <;> by_cases h1 : M ω ∈ B <;> simp [h0, h1]
    have hRHS : ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (M ω) ∂treeMeasure =
        treeMeasure {ω : Clocks | M ω ∈ B} := by
      rw [← lintegral_indicator_one hS_B]
      rfl
    rw [← hLHS, ← hRHS, h1]
  -- Upper bound on `A₁`: `I ≤ exp (-2) * P(M ∈ B)`
  have hUpper : treeMeasure {ω | ω (2, 1) ∈ A₁} * I ≤
      ENNReal.ofReal (Real.exp (-2)) *
        (treeMeasure {ω | ω (2, 1) ∈ A₁} * treeMeasure {ω | M ω ∈ B}) := by
    rw [← hfactor hA₁ (fun x hx => by linarith [mem_Ici.mp hx]),
      ← hmeas_factor hA₁ (fun x hx => by linarith [mem_Ici.mp hx])]
    rw [show {ω : Clocks | (attachment ω 0).2 ∈ A₁ ∧ (attachment ω 1).2 ∈ B ∧
          (attachment ω 2).2 ∈ C} =
        {ω : Clocks | (attachment ω 0).2 ∈ A₁ ∧ (attachment ω 1).2 ∈ B ∧
          1 ≤ (attachment ω 2).2} from rfl,
      row4_survival_integral hA₁ (fun x hx => by linarith [mem_Ici.mp hx])
        hB (fun y hy => hy.1)]
    calc ∫⁻ ω in {ω | (attachment ω 0).2 ∈ A₁ ∧ (attachment ω 1).2 ∈ B},
          ENNReal.ofReal (Real.exp (-(1 + min 1 (attachment ω 1).2 + min 1 (attachment ω 0).2)))
            ∂treeMeasure
      _ ≤ ∫⁻ _ in {ω | (attachment ω 0).2 ∈ A₁ ∧ (attachment ω 1).2 ∈ B},
            ENNReal.ofReal (Real.exp (-2)) ∂treeMeasure := by
          refine setLIntegral_mono'
            ((hA₁.preimage (measurable_attachment_snd 0)).inter
              (hB.preimage (measurable_attachment_snd 1)))
            (fun ω ⟨h0, h1⟩ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
          have hm0 : min (1 : ℝ) (attachment ω 0).2 = 1 := min_eq_left h0
          have hm1 : min (1 : ℝ) (attachment ω 1).2 = (attachment ω 1).2 :=
            min_eq_right (by linarith [h1.2])
          linarith [h1.1]
      _ = ENNReal.ofReal (Real.exp (-2)) *
            treeMeasure {ω | (attachment ω 0).2 ∈ A₁ ∧ (attachment ω 1).2 ∈ B} := by
          rw [setLIntegral_const]
  -- Lower bound on `A₂`: `exp (-7/4) * P(M ∈ B) ≤ I`
  have hLower : ENNReal.ofReal (Real.exp (-(7 / 4 : ℝ))) *
      (treeMeasure {ω | ω (2, 1) ∈ A₂} * treeMeasure {ω | M ω ∈ B}) ≤
      treeMeasure {ω | ω (2, 1) ∈ A₂} * I := by
    rw [← hfactor hA₂ (fun x hx => hx.1),
      ← hmeas_factor hA₂ (fun x hx => hx.1)]
    rw [show {ω : Clocks | (attachment ω 0).2 ∈ A₂ ∧ (attachment ω 1).2 ∈ B ∧
          (attachment ω 2).2 ∈ C} =
        {ω : Clocks | (attachment ω 0).2 ∈ A₂ ∧ (attachment ω 1).2 ∈ B ∧
          1 ≤ (attachment ω 2).2} from rfl,
      row4_survival_integral hA₂ (fun x hx => by linarith [hx.1])
        hB (fun y hy => hy.1)]
    calc ENNReal.ofReal (Real.exp (-(7 / 4 : ℝ))) *
          treeMeasure {ω | (attachment ω 0).2 ∈ A₂ ∧ (attachment ω 1).2 ∈ B}
      _ = ∫⁻ _ in {ω | (attachment ω 0).2 ∈ A₂ ∧ (attachment ω 1).2 ∈ B},
            ENNReal.ofReal (Real.exp (-(7 / 4 : ℝ))) ∂treeMeasure := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in {ω | (attachment ω 0).2 ∈ A₂ ∧ (attachment ω 1).2 ∈ B},
            ENNReal.ofReal (Real.exp (-(1 + min 1 (attachment ω 1).2 + min 1 (attachment ω 0).2)))
              ∂treeMeasure := by
          refine setLIntegral_mono'
            ((hA₂.preimage (measurable_attachment_snd 0)).inter
              (hB.preimage (measurable_attachment_snd 1)))
            (fun ω ⟨h0, h1⟩ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
          have hm0 : min (1 : ℝ) (attachment ω 0).2 ≤ 1 / 2 :=
            (min_le_right _ _).trans h0.2
          have hm1 : min (1 : ℝ) (attachment ω 1).2 ≤ 1 / 4 :=
            (min_le_right _ _).trans h1.2.le
          linarith
  -- Positivity & finiteness of `P(ω (2, 1) ∈ A₁)`, `P(ω (2, 1) ∈ A₂)`, and `P(M ∈ B)`
  have hmap21 : treeMeasure.map (fun ω : Clocks => ω (2, 1)) = expMeasure 1 := by
    unfold treeMeasure
    rw [Measure.infinitePi_map_eval, expMeasure_pairRate_eq]
  have hPA₁_pos : 0 < treeMeasure {ω | ω (2, 1) ∈ A₁} := by
    rw [show {ω : Clocks | ω (2, 1) ∈ A₁} = (fun ω => ω (2, 1)) ⁻¹' A₁ from rfl,
      ← Measure.map_apply (measurable_pi_apply (2, 1)) hA₁, hmap21,
      expMeasure_one_Ici zero_le_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hPA₂_pos : 0 < treeMeasure {ω | ω (2, 1) ∈ A₂} := by
    rw [show {ω : Clocks | ω (2, 1) ∈ A₂} = (fun ω => ω (2, 1)) ⁻¹' A₂ from rfl,
      ← Measure.map_apply (measurable_pi_apply (2, 1)) hA₂, hmap21]
    have hsub : Ico (1 / 3 : ℝ) (1 / 2 : ℝ) ⊆ A₂ := Ico_subset_Icc_self
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have hdiff : expMeasure 1 (Ico (1 / 3 : ℝ) (1 / 2 : ℝ)) =
        expMeasure 1 (Ici (1 / 3 : ℝ)) - expMeasure 1 (Ici (1 / 2 : ℝ)) := by
      rw [← measure_sdiff (Ici_subset_Ici.mpr (by norm_num)) measurableSet_Ici.nullMeasurableSet
        (measure_ne_top _ _)]
      congr 1; ext x; simp [Ico, Ici]
    rw [hdiff, expMeasure_one_Ici (by norm_num), expMeasure_one_Ici (by norm_num)]
    exact tsub_pos_of_lt (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _) |>.mpr
      (Real.exp_lt_exp.mpr (by norm_num)))
  have hPM_pos : 0 < treeMeasure {ω | M ω ∈ B} := by
    have hsub : {ω : Clocks | ω (3, 1) ∈ B ∧ ω (3, 2) ∈ B} ⊆ {ω : Clocks | M ω ∈ B} := by
      intro ω ⟨h1, h2⟩
      exact ⟨lt_min h1.1 h2.1, lt_of_le_of_lt (min_le_left _ _) h1.2⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have hmap3 : treeMeasure.map (fun ω : Clocks => (ω (3, 1), ω (3, 2))) =
        (expMeasure 1).prod (expMeasure 1) := by
      unfold treeMeasure
      have := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ × ℕ => expMeasure pairRate)
        (i := (3, 1)) (j := (3, 2)) (by decide)
      simpa only [expMeasure_pairRate_eq] using this
    rw [show {ω : Clocks | ω (3, 1) ∈ B ∧ ω (3, 2) ∈ B} =
        (fun ω : Clocks => (ω (3, 1), ω (3, 2))) ⁻¹' (B ×ˢ B) from rfl,
      ← Measure.map_apply ((measurable_pi_apply (3, 1)).prodMk (measurable_pi_apply (3, 2)))
        (hB.prod hB), hmap3, Measure.prod_prod]
    have hB_pos : 0 < expMeasure 1 B := by
      have hsub' : B = Ioi (0 : ℝ) \ Ici (1 / 4 : ℝ) := by
        ext x; simp [B, Ioo, Ioi, Ici]
      rw [hsub', measure_sdiff (fun x hx => show (0 : ℝ) < x from by
          have : (1 / 4 : ℝ) ≤ x := hx; linarith)
        measurableSet_Ici.nullMeasurableSet (measure_ne_top _ _),
        expMeasure_one_Ioi le_rfl, expMeasure_one_Ici (by norm_num)]
      exact tsub_pos_of_lt (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _) |>.mpr
        (Real.exp_lt_exp.mpr (by norm_num)))
    exact ENNReal.mul_pos hB_pos.ne' hB_pos.ne'
  have hI_le : I ≤ ENNReal.ofReal (Real.exp (-2)) * treeMeasure {ω | M ω ∈ B} := by
    rw [mul_left_comm] at hUpper
    exact (ENNReal.mul_le_mul_iff_right hPA₁_pos.ne' (measure_ne_top _ _)).mp hUpper
  have hI_ge : ENNReal.ofReal (Real.exp (-(7 / 4 : ℝ))) * treeMeasure {ω | M ω ∈ B} ≤ I := by
    rw [mul_left_comm] at hLower
    exact (ENNReal.mul_le_mul_iff_right hPA₂_pos.ne' (measure_ne_top _ _)).mp hLower
  have hcontra : ENNReal.ofReal (Real.exp (-(7 / 4 : ℝ))) ≤ ENNReal.ofReal (Real.exp (-2)) :=
    (ENNReal.mul_le_mul_iff_left hPM_pos.ne' (measure_ne_top _ _)).mp (hI_ge.trans hI_le)
  have hreal : Real.exp (-(7 / 4 : ℝ)) ≤ Real.exp (-2) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hcontra
  linarith [Real.exp_le_exp.mp hreal]

/-! ### Section 3: Joint density, rank-insertion law, and `provisional_lengths_regular` -/

private noncomputable def vecL (m : ℕ) (ω : Clocks) : Fin m → ℝ :=
  fun i => (attachment ω i.1).2

private lemma measurable_vecL (m : ℕ) : Measurable (vecL m) :=
  Measurable.of_eval fun i => measurable_attachment_snd i.1

private def mkOlderEdges : ∀ m, (Fin m → ℝ) → List (ℕ × ℝ)
  | 0, _ => []
  | m + 1, v => (m + 2, v (Fin.last m)) :: mkOlderEdges m (fun i => v i.castSucc)

private lemma mkOlderEdges_eq_olderEdges (m : ℕ) (ω : Clocks) :
    mkOlderEdges m (vecL m ω) = olderEdges ω m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [mkOlderEdges, olderEdges, vecL, Fin.val_last, Fin.val_castSucc]
    congr 1

private lemma mkOlderEdges_map_fst (m : ℕ) (v : Fin m → ℝ) :
    (mkOlderEdges m v).map Prod.fst = (List.range m).reverse.map (· + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [mkOlderEdges, List.map_cons, ih, List.range_succ, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

private lemma mkOlderEdges_nodup (m : ℕ) (v : Fin m → ℝ) :
    ((mkOlderEdges m v).map Prod.fst).Nodup := by
  rw [mkOlderEdges_map_fst]
  exact List.Nodup.map (fun _ _ h => by omega) (List.nodup_reverse.mpr List.nodup_range)

private lemma blockCount_eq_one_add_countP (es : List (ℕ × ℝ)) (t : ℝ) :
    blockCount es t = 1 + ((es.countP fun e => decide (t < e.2) : ℕ) : ℝ) := by
  induction es with
  | nil => simp [blockCount]
  | cons e es ih =>
    simp only [blockCount, ih, List.countP_cons]
    by_cases h : t < e.2
    · simp [h]; ring
    · simp [h]

private lemma mkOlderEdges_valid (m : ℕ) (v : Fin m → ℝ) (hv : ∀ i, 0 < v i) :
    ∀ e ∈ mkOlderEdges m v, 2 ≤ e.1 ∧ 0 < e.2 := by
  induction m with
  | zero => intro e he; simp [mkOlderEdges] at he
  | succ m ih =>
    intro e he
    simp only [mkOlderEdges, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨by omega, hv (Fin.last m)⟩
    · exact ih (fun i => v i.castSucc) (fun i => hv i.castSucc) e he'

private lemma sum_edgeDensity_eq (es : List (ℕ × ℝ))
    (hlabels : (es.map Prod.fst).Nodup) (hvalid : ∀ e ∈ es, 2 ≤ e.1 ∧ 0 < e.2) (t : ℝ) :
    ∑ j ∈ insert 1 (es.map Prod.fst).toFinset, edgeDensity es j t =
      if 0 ≤ t then ENNReal.ofReal (blockCount es t * Real.exp (-exposure es t)) else 0 := by
  classical
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte]
    have h1not : (1 : ℕ) ∉ (es.map Prod.fst).toFinset := by
      simp only [List.mem_toFinset, List.mem_map]
      rintro ⟨e, he, h1⟩
      have := (hvalid e he).1; omega
    rw [Finset.sum_insert h1not]
    have h1val : edgeDensity es 1 t = ENNReal.ofReal (Real.exp (-exposure es t)) := by
      simp [edgeDensity, IsLive, ht]
    rw [h1val]
    have hsum_es : ∑ j ∈ (es.map Prod.fst).toFinset, edgeDensity es j t =
        ((es.countP fun e => decide (t < e.2) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-exposure es t)) := by
      rw [List.sum_toFinset _ hlabels]
      clear h1not h1val
      induction es with
      | nil => simp
      | cons e es ih =>
        have hnd : e.1 ∉ es.map Prod.fst ∧ (es.map Prod.fst).Nodup := by simpa using hlabels
        have hv_e := hvalid e (List.mem_cons_self ..)
        have hv_es : ∀ e' ∈ es, 2 ≤ e'.1 ∧ 0 < e'.2 := fun e' he' =>
          hvalid e' (List.mem_cons_of_mem _ he')
        have hhead : edgeDensity (e :: es) e.1 t =
            (if t < e.2 then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (Real.exp (-exposure (e :: es) t)) := by
          have hlive : IsLive (e :: es) e.1 t ↔ t < e.2 := by
            unfold IsLive
            constructor
            · rintro (h1 | ⟨h', hh', hlt⟩)
              · omega
              · rcases List.mem_cons.mp hh' with hEq | hmem
                · have : h' = e.2 := (Prod.mk.inj hEq).2; rwa [← this]
                · exact absurd (List.mem_map.mpr ⟨(e.1, h'), hmem, rfl⟩) hnd.1
            · intro hlt; exact Or.inr ⟨e.2, List.mem_cons_self .., hlt⟩
          by_cases hlt : t < e.2
          · simp [edgeDensity, hlive, ht, hlt]
          · simp [edgeDensity, hlive, ht, hlt]
        have htail : (es.map Prod.fst).map (fun j => edgeDensity (e :: es) j t) =
            (es.map Prod.fst).map (fun j =>
              (if IsLive es j t then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (Real.exp (-exposure (e :: es) t))) := by
          apply List.map_congr_left
          intro j hj
          have hjne : j ≠ e.1 := fun hEq => hnd.1 (hEq ▸ hj)
          have hlive : IsLive (e :: es) j t ↔ IsLive es j t := by
            unfold IsLive
            simp only [List.mem_cons]
            constructor
            · rintro (rfl | ⟨h', hEq | hmem, hlt⟩)
              · exact Or.inl rfl
              · exact absurd (Prod.mk.inj hEq).1 hjne
              · exact Or.inr ⟨h', hmem, hlt⟩
            · rintro (rfl | ⟨h', hmem, hlt⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨h', Or.inr hmem, hlt⟩
          by_cases hl : IsLive es j t
          · simp [edgeDensity, hlive, ht, hl]
          · simp [edgeDensity, hlive, ht, hl]
        have hsum_tail : ((es.map Prod.fst).map fun j =>
              (if IsLive es j t then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (Real.exp (-exposure (e :: es) t))).sum =
            ((es.countP fun e' => decide (t < e'.2) : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (Real.exp (-exposure (e :: es) t)) := by
          have ih' := ih hnd.2 hv_es
          have hfact : ∀ (l : List ℕ) (c : ℝ≥0∞),
              (l.map fun j => (if IsLive es j t then (1 : ℝ≥0∞) else 0) * c).sum =
                (l.map fun j => if IsLive es j t then (1 : ℝ≥0∞) else 0).sum * c := by
            intro l c
            induction l with
            | nil => simp
            | cons x l ihl =>
              simp only [List.map_cons, List.sum_cons, ihl, add_mul]
          have ih_fact : (es.map Prod.fst |>.map fun j => edgeDensity es j t).sum =
              (es.map Prod.fst |>.map fun j => if IsLive es j t then (1 : ℝ≥0∞) else 0).sum *
                ENNReal.ofReal (Real.exp (-exposure es t)) := by
            rw [← hfact]
            congr 1
            apply List.map_congr_left
            intro j _
            by_cases hl : IsLive es j t <;> simp [edgeDensity, ht, hl]
          rw [ih_fact] at ih'
          have hpos : ENNReal.ofReal (Real.exp (-exposure es t)) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          have hne_top : ENNReal.ofReal (Real.exp (-exposure es t)) ≠ ⊤ := ENNReal.ofReal_ne_top
          have hcnt : (es.map Prod.fst |>.map fun j =>
                if IsLive es j t then (1 : ℝ≥0∞) else 0).sum =
              ((es.countP fun e' => decide (t < e'.2) : ℕ) : ℝ≥0∞) :=
            (ENNReal.mul_left_inj hpos hne_top).mp ih'
          rw [hfact, hcnt]
        simp only [List.map_cons, List.sum_cons, hhead, htail, hsum_tail, List.countP_cons]
        by_cases hlt : t < e.2
        · simp [hlt, add_mul, add_comm]
        · simp [hlt]
    rw [hsum_es, blockCount_eq_one_add_countP]
    have hbc_nn : 0 ≤ (1 : ℝ) + ((es.countP fun e => decide (t < e.2) : ℕ) : ℝ) := by positivity
    rw [ENNReal.ofReal_mul hbc_nn, ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_natCast, add_mul, one_mul]
  · simp only [ht, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ => by simp [edgeDensity, ht]

private lemma chooseEdge_snd_density (es : List (ℕ × ℝ)) (n : ℕ)
    (hlabels : (es.map Prod.fst).Nodup) (hvalid : ∀ e ∈ es, 2 ≤ e.1 ∧ 0 < e.2)
    (s : Set ℝ) (hs : MeasurableSet s) :
    treeMeasure {ω | (chooseEdge (fun k => ω (n, k)) es).2 ∈ s} =
      ∫⁻ t in s, if 0 < t then
        ENNReal.ofReal (blockCount es t * Real.exp (-exposure es t)) else 0 := by
  let J : Finset ℕ := insert 1 (es.map Prod.fst).toFinset
  have hunion : {ω : Clocks | (chooseEdge (fun k => ω (n, k)) es).2 ∈ s} =
      ⋃ j ∈ J, {ω : Clocks | (chooseEdge (fun k => ω (n, k)) es).1 = j ∧
        (chooseEdge (fun k => ω (n, k)) es).2 ∈ s} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro hs'
      refine ⟨(chooseEdge (fun k => ω (n, k)) es).1, ?_, rfl, hs'⟩
      rcases chooseEdge_fst_mem (fun k => ω (n, k)) es with h1 | ⟨h, hh⟩
      · exact h1 ▸ Finset.mem_insert_self 1 _
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨((chooseEdge (fun k => ω (n, k)) es).1, h), hh, rfl⟩))
    · rintro ⟨_, _, _, hs'⟩; exact hs'
  have hdisj : Set.PairwiseDisjoint (J : Set ℕ) (fun j =>
      {ω : Clocks | (chooseEdge (fun k => ω (n, k)) es).1 = j ∧
        (chooseEdge (fun k => ω (n, k)) es).2 ∈ s}) := by
    intro j1 _ j2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hmeas_piece : ∀ j ∈ J, MeasurableSet {ω : Clocks |
      (chooseEdge (fun k => ω (n, k)) es).1 = j ∧
      (chooseEdge (fun k => ω (n, k)) es).2 ∈ s} := fun j _ =>
    ((MeasurableSet.singleton j).preimage (measurable_fst.comp (measurable_chooseEdge es n))).inter
      (hs.preimage (measurable_snd.comp (measurable_chooseEdge es n)))
  rw [hunion, measure_biUnion_finset hdisj hmeas_piece]
  simp_rw [fun j => attachment_target_density es n hlabels hvalid j s hs]
  have hmeas_ed : ∀ j : ℕ, Measurable (edgeDensity es j) := fun j => by
    unfold edgeDensity
    have hlive_meas : MeasurableSet {t : ℝ | 0 ≤ t ∧ IsLive es j t} := by
      have hIsLive : MeasurableSet {t : ℝ | IsLive es j t} := by
        unfold IsLive
        by_cases hj1 : j = 1
        · subst hj1; simp
        · have : {t : ℝ | j = 1 ∨ ∃ h, (j, h) ∈ es ∧ t < h} =
              ⋃ e ∈ (es.filter (fun e => decide (e.1 = j))).toFinset, Iio e.2 := by
            ext t
            simp only [mem_ofPred_eq, hj1, false_or, mem_iUnion, List.mem_toFinset,
              List.mem_filter, decide_eq_true_eq, mem_Iio, exists_prop]
            constructor
            · rintro ⟨h, hh, hlt⟩; exact ⟨(j, h), ⟨hh, rfl⟩, hlt⟩
            · rintro ⟨⟨j', h⟩, ⟨hh, rfl⟩, hlt⟩; exact ⟨h, hh, hlt⟩
          rw [this]
          exact Finset.measurableSet_biUnion _ fun e _ => measurableSet_Iio
      exact measurableSet_Ici.inter hIsLive
    have hexp_meas : Measurable (exposure es) := by
      unfold exposure
      refine measurable_id.add ?_
      clear hlabels hvalid hunion hdisj hmeas_piece hlive_meas J
      induction es with
      | nil => exact measurable_const
      | cons e es ih =>
        have hEq : (fun t : ℝ => ((e :: es).map fun e' => min t e'.2).sum) =
            fun t => min t e.2 + (es.map fun e' => min t e'.2).sum := by
          funext t; simp
        rw [hEq]
        exact (measurable_id.min measurable_const).add ih
    exact Measurable.ite hlive_meas
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hexp_meas.neg))
      measurable_const
  have hsum_lint : ∑ j ∈ J, ∫⁻ t in s, edgeDensity es j t =
      ∫⁻ t in s, ∑ j ∈ J, edgeDensity es j t := by
    classical
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a S ha ihS =>
      rw [Finset.sum_insert ha, ihS]
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hmeas_ed a)]
  rw [hsum_lint]
  dsimp only [J]
  simp_rw [sum_edgeDensity_eq es hlabels hvalid]
  refine lintegral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' hs]
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne0] with t ht _
  by_cases hpos : 0 < t
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpos.le h),
      ite_eq_left_iff.mpr (fun h => absurd hpos h)]
  · have hle : ¬ 0 ≤ t := fun h => hpos (lt_of_le_of_ne h (Ne.symm ht))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hle),
      ite_eq_right_iff.mpr (fun h => absurd h hpos)]

private noncomputable def stepDensity (m : ℕ) (v : Fin m → ℝ) (t : ℝ) : ℝ≥0∞ :=
  if 0 < t then
    ENNReal.ofReal (blockCount (mkOlderEdges m v) t * Real.exp (-exposure (mkOlderEdges m v) t))
  else 0

private noncomputable def jointDensity : ∀ m, (Fin m → ℝ) → ℝ≥0∞
  | 0, _ => 1
  | m + 1, v =>
      jointDensity m (fun i => v i.castSucc) *
        stepDensity m (fun i => v i.castSucc) (v (Fin.last m))

private lemma measurable_exposure_mkOlderEdges (m : ℕ) :
    Measurable fun p : (Fin m → ℝ) × ℝ => exposure (mkOlderEdges m p.1) p.2 := by
  induction m with
  | zero => exact measurable_snd.add measurable_const
  | succ m ih =>
    have hEq : (fun p : (Fin (m + 1) → ℝ) × ℝ => exposure (mkOlderEdges (m + 1) p.1) p.2) =
        fun p => min p.2 (p.1 (Fin.last m)) +
          exposure (mkOlderEdges m (fun i => p.1 i.castSucc)) p.2 := by
      funext p; simp [exposure, mkOlderEdges]; ring
    rw [hEq]
    exact (measurable_snd.min ((measurable_pi_apply (Fin.last m)).comp measurable_fst)).add
      (ih.comp ((Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk measurable_snd))

private lemma measurable_blockCount_mkOlderEdges (m : ℕ) :
    Measurable fun p : (Fin m → ℝ) × ℝ => blockCount (mkOlderEdges m p.1) p.2 := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hEq : (fun p : (Fin (m + 1) → ℝ) × ℝ => blockCount (mkOlderEdges (m + 1) p.1) p.2) =
        fun p => (if p.2 < p.1 (Fin.last m) then (1 : ℝ) else 0) +
          blockCount (mkOlderEdges m (fun i => p.1 i.castSucc)) p.2 := by
      funext p
      simp only [blockCount, mkOlderEdges]
      by_cases h : p.2 < p.1 (Fin.last m)
      · simp [h]
      · simp [h]
    rw [hEq]
    refine (Measurable.ite
      (measurableSet_lt measurable_snd ((measurable_pi_apply (Fin.last m)).comp measurable_fst))
      measurable_const measurable_const).add ?_
    exact ih.comp ((Measurable.of_eval fun i =>
      (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk measurable_snd)

private lemma measurable_stepDensity (m : ℕ) :
    Measurable fun p : (Fin m → ℝ) × ℝ => stepDensity m p.1 p.2 := by
  unfold stepDensity
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (ENNReal.measurable_ofReal.comp ((measurable_blockCount_mkOlderEdges m).mul
      (Real.measurable_exp.comp (measurable_exposure_mkOlderEdges m).neg)))
    measurable_const

private lemma measurable_jointDensity (m : ℕ) : Measurable (jointDensity m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hEq : jointDensity (m + 1) = fun v =>
        jointDensity m (fun i => v i.castSucc) *
          stepDensity m (fun i => v i.castSucc) (v (Fin.last m)) := rfl
    rw [hEq]
    exact (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.castSucc)).mul
      ((measurable_stepDensity m).comp
        ((Measurable.of_eval fun i => measurable_pi_apply i.castSucc).prodMk
          (measurable_pi_apply (Fin.last m))))

private lemma jointDensity_eq_zero_of_not_pos (m : ℕ) (v : Fin m → ℝ)
    (h : ∃ i, ¬ 0 < v i) : jointDensity m v = 0 := by
  induction m with
  | zero => obtain ⟨i, _⟩ := h; exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨i, hi⟩ := h
    unfold jointDensity
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast; simp [stepDensity, hlast]
    · intro j hj
      rw [ih (fun k => v k.castSucc) ⟨j, hj⟩, zero_mul]

private lemma attachment_eq_of_eq_le {ω₁ ω₂ : Clocks} :
    ∀ n, (∀ r ≤ n + 2, ∀ k, ω₁ (r, k) = ω₂ (r, k)) → attachment ω₁ n = attachment ω₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h
    have hold : olderEdges ω₁ n = olderEdges ω₂ n := by
      have hrec : ∀ m ≤ n, olderEdges ω₁ m = olderEdges ω₂ m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          simp only [olderEdges]
          have h1 : (attachment ω₁ m).2 = (attachment ω₂ m).2 :=
            congrArg Prod.snd (ih m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
              (fun r hr k => h r (by omega) k))
          have h2 : olderEdges ω₁ m = olderEdges ω₂ m := ihm (Nat.le_of_succ_le hm)
          rw [h2]
          congr 1
          exact Prod.ext rfl (by simpa [attachment, h2] using h1)
      exact hrec n le_rfl
    unfold attachment
    rw [hold]
    have hrow : (fun k => ω₁ (n + 2, k)) = (fun k => ω₂ (n + 2, k)) :=
      funext fun k => h (n + 2) le_rfl k
    rw [hrow]

private lemma map_vecL_eq_withDensity (m : ℕ) :
    treeMeasure.map (vecL m) =
      (Measure.pi fun _ : Fin m => (volume : Measure ℝ)).withDensity (jointDensity m) := by
  induction m with
  | zero =>
    ext s hs
    rw [Measure.map_apply (measurable_vecL 0) hs, withDensity_apply _ hs]
    have hsub : s = ∅ ∨ s = Set.univ := by
      by_cases h : (Fin.elim0 : Fin 0 → ℝ) ∈ s
      · right; ext x; simp [Subsingleton.elim x Fin.elim0, h]
      · left; ext x; simp [Subsingleton.elim x Fin.elim0, h]
    rcases hsub with rfl | rfl
    · simp
    · simp [jointDensity]
  | succ m ih =>
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
    have hvol : (Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)).map e =
        (volume : Measure ℝ).prod (Measure.pi fun _ : Fin m => (volume : Measure ℝ)) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (volume : Measure ℝ)) (Fin.last m)).map_eq
    have he_inv : ∀ t u, e.symm (t, u) (Fin.last m) = t ∧
        ∀ i : Fin m, e.symm (t, u) i.castSucc = u i := by
      intro t u
      constructor
      · simp [e, MeasurableEquiv.piFinSuccAbove]
      · intro i
        simp [e, MeasurableEquiv.piFinSuccAbove]
    ext S hS
    rw [Measure.map_apply (measurable_vecL (m + 1)) hS, withDensity_apply _ hS]
    -- Split `treeMeasure` at row `m + 2`
    let split : Clocks → ({q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ) × (ℕ → ℝ) := fun ω =>
      (fun p => ω p.1, fun k => ω (m + 2, k))
    have hsplit_meas : Measurable split :=
      (Measurable.of_eval fun p => measurable_pi_apply p.1).prodMk
        (Measurable.of_eval fun k => measurable_pi_apply (m + 2, k))
    let liftClock : ({q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ) → Clocks := fun u q =>
      if h : q.1 ≠ m + 2 then u ⟨q, h⟩ else 0
    have hlift_meas : Measurable liftClock :=
      Measurable.of_eval fun q => by
        by_cases h : q.1 ≠ m + 2
        · have hEq : (fun u : {q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ => liftClock u q) =
              fun u => u ⟨q, h⟩ := by funext u; simp [liftClock, h]
          rw [hEq]
          exact measurable_pi_apply _
        · have hEq : (fun u : {q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ => liftClock u q) =
              fun _ => 0 := by funext u; simp [liftClock, h]
          rw [hEq]
          exact measurable_const
    have hvec_lift : ∀ ω : Clocks, vecL m (liftClock (fun p => ω p.1)) = vecL m ω := by
      intro ω; funext i
      have := attachment_eq_of_eq_le (ω₁ := liftClock (fun p => ω p.1)) (ω₂ := ω) i.1
        (fun r hr k => by
          have hne : r ≠ m + 2 := by omega
          simp [liftClock, hne])
      exact congrArg Prod.snd this
    let T : Set (({q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ) × (ℕ → ℝ)) :=
      {p | e.symm ((chooseEdge p.2 (mkOlderEdges m (vecL m (liftClock p.1)))).2,
          vecL m (liftClock p.1)) ∈ S}
    have hce_T : Measurable fun p : ({q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ) × (ℕ → ℝ) =>
        (chooseEdge p.2 (mkOlderEdges m (vecL m (liftClock p.1)))).2 := by
      have hrec : ∀ k (u_fn : ({q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ) → Fin k → ℝ),
          Measurable u_fn →
          Measurable fun p : ({q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ) × (ℕ → ℝ) =>
            chooseEdge p.2 (mkOlderEdges k (u_fn p.1)) := by
        intro k
        induction k with
        | zero =>
          intro _ _
          exact measurable_const.prodMk ((measurable_pi_apply 1).comp measurable_snd)
        | succ k ihk =>
          intro u_fn hu
          have hprev := ihk (fun x i => u_fn x i.castSucc)
            (Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp hu)
          have hc : Measurable fun p : ({q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ) × (ℕ → ℝ) =>
              p.2 (k + 2) := (measurable_pi_apply (k + 2)).comp measurable_snd
          have hlast : Measurable fun p : ({q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ) × (ℕ → ℝ) =>
              u_fn p.1 (Fin.last k) :=
            (measurable_pi_apply (Fin.last k)).comp (hu.comp measurable_fst)
          exact Measurable.ite
            ((measurableSet_lt hc hlast).inter (measurableSet_lt hc (measurable_snd.comp hprev)))
            (measurable_const.prodMk hc) hprev
      exact measurable_snd.comp (hrec m (fun x => vecL m (liftClock x))
        ((measurable_vecL m).comp hlift_meas))
    have hT : MeasurableSet T :=
      hS.preimage (e.symm.measurable.comp
        (hce_T.prodMk (((measurable_vecL m).comp hlift_meas).comp measurable_fst)))
    have hpre : vecL (m + 1) ⁻¹' S = split ⁻¹' T := by
      ext ω
      simp only [mem_preimage, T, split, mem_ofPred_eq]
      have hEq : vecL (m + 1) ω =
          e.symm ((chooseEdge (fun k => ω (m + 2, k))
            (mkOlderEdges m (vecL m (liftClock (fun p => ω p.1))))).2,
            vecL m (liftClock (fun p => ω p.1))) := by
        funext i
        rw [hvec_lift ω, mkOlderEdges_eq_olderEdges]
        refine Fin.lastCases ?_ ?_ i
        · rw [(he_inv _ _).1]; rfl
        · intro j; rw [(he_inv _ _).2 j]; rfl
      rw [hEq]
    rw [hpre, ← Measure.map_apply hsplit_meas hT, treeMeasure_split_row (m + 2),
      Measure.prod_apply hT]
    have hrow_map : treeMeasure.map (fun ω k => ω (m + 2, k)) =
        Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ) := by
      have hcomp : (fun ω : Clocks => fun k => ω (m + 2, k)) = Prod.snd ∘ split := rfl
      rw [hcomp, ← Measure.map_map measurable_snd hsplit_meas, treeMeasure_split_row (m + 2),
        Measure.map_snd_prod, measure_univ, one_smul]
    have hfst_map : treeMeasure.map (fun ω (p : {q : ℕ × ℕ // q.1 ≠ m + 2}) => ω p.1) =
        Measure.infinitePi fun _ : {q : ℕ × ℕ // q.1 ≠ m + 2} => expMeasure (1 : ℝ) := by
      have hcomp : (fun ω (p : {q : ℕ × ℕ // q.1 ≠ m + 2}) => ω p.1) = Prod.fst ∘ split := rfl
      rw [hcomp, ← Measure.map_map measurable_fst hsplit_meas, treeMeasure_split_row (m + 2),
        Measure.map_fst_prod, measure_univ, one_smul]
    have hmeas_inner : Measurable fun u : {q : ℕ × ℕ // q.1 ≠ m + 2} → ℝ =>
        (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) (Prod.mk u ⁻¹' T) := by
      have hm := Measurable.lintegral_prod_right'
        (ν := Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ)) (measurable_one.indicator hT)
      convert hm using 1
      funext u
      rw [← lintegral_indicator_one (hT.preimage (measurable_prodMk_left (x := u)))]
      rfl
    rw [← hfst_map, lintegral_map hmeas_inner (Measurable.of_eval fun p => measurable_pi_apply p.1)]
    -- Rewrite via `vecL m` and `ih`
    have hslice_eq : ∀ u : Fin m → ℝ, (∀ i, 0 < u i) →
        (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ))
          {c : ℕ → ℝ | e.symm ((chooseEdge c (mkOlderEdges m u)).2, u) ∈ S} =
        ∫⁻ t, S.indicator 1 (e.symm (t, u)) * stepDensity m u t := by
      intro u hu
      let s_u : Set ℝ := {t : ℝ | e.symm (t, u) ∈ S}
      have hs_u : MeasurableSet s_u :=
        hS.preimage (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have hset : {c : ℕ → ℝ | e.symm ((chooseEdge c (mkOlderEdges m u)).2, u) ∈ S} =
          (fun c : ℕ → ℝ => (chooseEdge c (mkOlderEdges m u)).2) ⁻¹' s_u := rfl
      have hmeas_ce : Measurable fun c : ℕ → ℝ => (chooseEdge c (mkOlderEdges m u)).2 := by
        have hrec : ∀ es : List (ℕ × ℝ), Measurable fun c : ℕ → ℝ => (chooseEdge c es) := by
          intro es
          induction es with
          | nil => exact measurable_const.prodMk (measurable_pi_apply 1)
          | cons hd tl ihtl =>
            exact Measurable.ite
              ((measurableSet_lt (measurable_pi_apply hd.1) measurable_const).inter
                (measurableSet_lt (measurable_pi_apply hd.1) (measurable_snd.comp ihtl)))
              (measurable_const.prodMk (measurable_pi_apply hd.1)) ihtl
        exact measurable_snd.comp (hrec (mkOlderEdges m u))
      rw [hset, ← hrow_map, Measure.map_apply
        (Measurable.of_eval fun k => measurable_pi_apply (m + 2, k)) (hs_u.preimage hmeas_ce)]
      change treeMeasure {ω : Clocks |
        (chooseEdge (fun k => ω (m + 2, k)) (mkOlderEdges m u)).2 ∈ s_u} = _
      rw [chooseEdge_snd_density (mkOlderEdges m u) (m + 2)
        (mkOlderEdges_nodup m u) (mkOlderEdges_valid m u hu) s_u hs_u,
        ← lintegral_indicator hs_u]
      congr 1; funext t
      by_cases ht : t ∈ s_u
      · have hS_mem : e.symm (t, u) ∈ S := ht
        simp [ht, hS_mem, stepDensity]
      · have hS_nmem : e.symm (t, u) ∉ S := ht
        simp [ht, hS_nmem, stepDensity]
    have hae_pos : ∀ᵐ ω ∂treeMeasure, ∀ i : Fin m, 0 < vecL m ω i := by
      rw [ae_iff]
      have hbad : MeasurableSet {u : Fin m → ℝ | ¬ ∀ i : Fin m, 0 < u i} := by
        have hEq : {u : Fin m → ℝ | ¬ ∀ i : Fin m, 0 < u i} =
            (⋂ i : Fin m, {u : Fin m → ℝ | 0 < u i})ᶜ := by ext u; simp
        rw [hEq]
        exact (MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const (measurable_pi_apply i)).compl
      have hpre_bad : {ω : Clocks | ¬ ∀ i : Fin m, 0 < vecL m ω i} =
          vecL m ⁻¹' {u : Fin m → ℝ | ¬ ∀ i : Fin m, 0 < u i} := rfl
      rw [hpre_bad, ← Measure.map_apply (measurable_vecL m) hbad, ih, withDensity_apply _ hbad]
      have hzero : ∀ u ∈ {u : Fin m → ℝ | ¬ ∀ i : Fin m, 0 < u i}, jointDensity m u = 0 := by
        intro u hu
        have hu' : ∃ i, ¬ 0 < u i := by
          by_contra hall; push Not at hall; exact hu hall
        exact jointDensity_eq_zero_of_not_pos m u hu'
      exact setLIntegral_eq_zero hbad hzero
    have hcongr_ae : (fun ω : Clocks =>
          (Measure.infinitePi fun _ : ℕ => expMeasure (1 : ℝ))
            (Prod.mk (fun p : {q : ℕ × ℕ // q.1 ≠ m + 2} => ω p.1) ⁻¹' T)) =ᵐ[treeMeasure]
        fun ω : Clocks => ∫⁻ t, S.indicator 1 (e.symm (t, vecL m ω)) *
          stepDensity m (vecL m ω) t := by
      filter_upwards [hae_pos] with ω hpos
      have hsub : Prod.mk (fun p : {q : ℕ × ℕ // q.1 ≠ m + 2} => ω p.1) ⁻¹' T =
          {c : ℕ → ℝ | e.symm ((chooseEdge c (mkOlderEdges m (vecL m ω))).2, vecL m ω) ∈ S} := by
        ext c; simp [T, hvec_lift ω]
      rw [hsub, hslice_eq (vecL m ω) hpos]
    rw [lintegral_congr_ae hcongr_ae]
    have hmeas_F : Measurable fun u : Fin m → ℝ =>
        ∫⁻ t, S.indicator 1 (e.symm (t, u)) * stepDensity m u t := by
      have hm : Measurable fun p : (Fin m → ℝ) × ℝ =>
          S.indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (e.symm (p.2, p.1)) *
            stepDensity m p.1 p.2 :=
        ((measurable_one.indicator hS).comp
          (e.symm.measurable.comp (measurable_snd.prodMk measurable_fst))).mul
          (measurable_stepDensity m)
      exact hm.lintegral_prod_right'
    rw [← lintegral_map hmeas_F (measurable_vecL m), ih,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_jointDensity m) hmeas_F]
    -- Combine into `(m + 1)`-dimensional Lebesgue integral
    have hprod_eq : ∫⁻ u, jointDensity m u *
          (∫⁻ t, S.indicator 1 (e.symm (t, u)) * stepDensity m u t)
          ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) =
        ∫⁻ p : ℝ × (Fin m → ℝ), S.indicator 1 (e.symm p) *
          (jointDensity m p.2 * stepDensity m p.2 p.1)
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m => (volume : Measure ℝ))) := by
      have hm_prod : Measurable fun p : ℝ × (Fin m → ℝ) =>
          S.indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) (e.symm p) *
            (jointDensity m p.2 * stepDensity m p.2 p.1) :=
        ((measurable_one.indicator hS).comp e.symm.measurable).mul
          (((measurable_jointDensity m).comp measurable_snd).mul
            ((measurable_stepDensity m).comp (measurable_snd.prodMk measurable_fst)))
      rw [lintegral_prod_symm _ hm_prod.aemeasurable]
      congr 1; funext u
      rw [← lintegral_const_mul (jointDensity m u)
        (f := fun t : ℝ => S.indicator 1 (e.symm (t, u)) * stepDensity m u t)
        (((measurable_one.indicator hS).comp
          (e.symm.measurable.comp (measurable_id.prodMk measurable_const))).mul
          ((measurable_stepDensity m).comp (measurable_const.prodMk measurable_id)))]
      congr 1; funext t; ring
    change ∫⁻ u, jointDensity m u *
          (∫⁻ t, S.indicator 1 (e.symm (t, u)) * stepDensity m u t)
          ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) = _
    rw [hprod_eq, ← hvol, lintegral_map
      (f := fun p : ℝ × (Fin m → ℝ) =>
        S.indicator 1 (e.symm p) * (jointDensity m p.2 * stepDensity m p.2 p.1))
      (((measurable_one.indicator hS).comp e.symm.measurable).mul
        (((measurable_jointDensity m).comp measurable_snd).mul
          ((measurable_stepDensity m).comp (measurable_snd.prodMk measurable_fst))))
      e.measurable, ← lintegral_indicator hS]
    congr 1; funext v
    have hev1 : (e v).1 = v (Fin.last m) := rfl
    have hev2 : (e v).2 = fun i : Fin m => v i.castSucc := by
      funext i
      change v ((Fin.last m).succAbove i) = v i.castSucc
      rw [Fin.succAbove_last]
    rw [e.symm_apply_apply, hev1, hev2]
    by_cases hv : v ∈ S
    · simp [hv, jointDensity]
    · simp [hv]

/-! #### Symmetric-exponent factorization and Weyl-chamber permutation law -/

private noncomputable def rankWeight (m : ℕ) (v : Fin m → ℝ) : ℕ :=
  ∏ k : Fin m, (1 + (Finset.univ.filter fun j : Fin m => j < k ∧ v k < v j).card)

private noncomputable def symExposure (m : ℕ) (v : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, v k + (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, min (v i) (v j)

private lemma symExposure_succ (m : ℕ) (v : Fin (m + 1) → ℝ) :
    symExposure (m + 1) v =
      symExposure m (fun i => v i.castSucc) +
        exposure (mkOlderEdges m (fun i => v i.castSucc)) (v (Fin.last m)) := by
  have hexp : ∀ k (u : Fin k → ℝ) (t : ℝ),
      exposure (mkOlderEdges k u) t = t + ∑ i : Fin k, min t (u i) := by
    intro k
    induction k with
    | zero => intro u t; simp [exposure, mkOlderEdges]
    | succ k ihk =>
      intro u t
      simp only [exposure, mkOlderEdges, List.map_cons, List.sum_cons, Fin.sum_univ_castSucc]
      have := ihk (fun i => u i.castSucc) t
      unfold exposure at this
      linarith
  rw [hexp]
  unfold symExposure
  rw [Fin.sum_univ_castSucc (f := v)]
  have hdouble : ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, min (v i) (v j) =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, min (v i.castSucc) (v j.castSucc)) +
        2 * ∑ i : Fin m, min (v (Fin.last m)) (v i.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j ∈ Finset.univ.erase (Fin.last m), min (v (Fin.last m)) (v j) =
        ∑ i : Fin m, min (v (Fin.last m)) (v i.castSucc) := by
      refine (Finset.sum_bij (fun (i : Fin m) _ => i.castSucc) ?_ ?_ ?_ ?_).symm
      · intro i _; simp [Fin.castSucc_ne_last]
      · intro a _ b _ h; exact Fin.castSucc_injective m h
      · intro b hb
        refine Fin.lastCases (fun h => absurd rfl h) (fun i _ => ⟨i, Finset.mem_univ i, rfl⟩)
          b (Finset.mem_erase.mp hb).1
      · intro _ _; rfl
    have hcast : ∀ i : Fin m,
        ∑ j ∈ Finset.univ.erase i.castSucc, min (v i.castSucc) (v j) =
        (∑ j ∈ Finset.univ.erase i, min (v i.castSucc) (v j.castSucc)) +
          min (v (Fin.last m)) (v i.castSucc) := by
      intro i
      have hmem : Fin.last m ∈ Finset.univ.erase i.castSucc :=
        Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem, add_comm, min_comm (v i.castSucc) (v (Fin.last m))]
      congr 1
      refine (Finset.sum_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_ ?_).symm
      · intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [Fin.castSucc_ne_last, Fin.castSucc_inj, hne]
      · intro a _ b _ h; exact Fin.castSucc_injective m h
      · intro b hb
        have hb1 := (Finset.mem_erase.mp hb).1
        have hb2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        refine Fin.lastCases (fun h _ => absurd rfl h) (fun j _ hj2 => ?_) b hb1 hb2
        exact ⟨j, Finset.mem_erase.mpr ⟨fun h => hj2 (congrArg Fin.castSucc h), Finset.mem_univ _⟩,
          rfl⟩
      · intro _ _; rfl
    simp_rw [hcast, Finset.sum_add_distrib, hlast]
    ring
  rw [hdouble]; ring

private lemma blockCount_mkOlderEdges_eq (m : ℕ) (v : Fin (m + 1) → ℝ) :
    blockCount (mkOlderEdges m (fun i => v i.castSucc)) (v (Fin.last m)) =
      (1 + (Finset.univ.filter fun j : Fin (m + 1) =>
        j < Fin.last m ∧ v (Fin.last m) < v j).card : ℝ) := by
  have hcnt : ∀ k (u : Fin k → ℝ) (t : ℝ),
      (mkOlderEdges k u).countP (fun e => decide (t < e.2)) =
        (Finset.univ.filter fun i : Fin k => t < u i).card := by
    intro k
    induction k with
    | zero => intro u t; simp [mkOlderEdges]
    | succ k ihk =>
      intro u t
      simp only [mkOlderEdges, List.countP_cons, ihk (fun i => u i.castSucc) t]
      have hcard : (Finset.univ.filter fun i : Fin (k + 1) => t < u i).card =
          (Finset.univ.filter fun i : Fin k => t < u i.castSucc).card +
            (if t < u (Fin.last k) then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
      rw [hcard]
      by_cases h : t < u (Fin.last k) <;> simp [h]
  rw [blockCount_eq_one_add_countP, hcnt]
  have hbij : (Finset.univ.filter fun i : Fin m => v (Fin.last m) < v i.castSucc).card =
      (Finset.univ.filter fun j : Fin (m + 1) => j < Fin.last m ∧ v (Fin.last m) < v j).card := by
    refine Finset.card_bij (fun (i : Fin m) _ => i.castSucc) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨Fin.castSucc_lt_last i, hi⟩
    · intro a _ b _ h; exact Fin.castSucc_injective m h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine Fin.lastCases (fun h => absurd h.1 (lt_irrefl _)) (fun i hi => ?_) b hb
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2⟩, rfl⟩
  rw [hbij]

private lemma jointDensity_eq_rankWeight_mul_exp (m : ℕ) (v : Fin m → ℝ) (hv : ∀ i, 0 < v i) :
    jointDensity m v = (rankWeight m v : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-symExposure m v)) := by
  induction m with
  | zero => simp [jointDensity, rankWeight, symExposure]
  | succ m ih =>
    unfold jointDensity
    rw [ih (fun i => v i.castSucc) (fun i => hv i.castSucc)]
    simp only [stepDensity, hv (Fin.last m), ↓reduceIte, blockCount_mkOlderEdges_eq]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _),
      ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    have hmul : (rankWeight m (fun i => v i.castSucc) : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-symExposure m (fun i => v i.castSucc))) *
          ((1 + ((Finset.univ.filter fun j : Fin (m + 1) =>
            j < Fin.last m ∧ v (Fin.last m) < v j).card : ℝ≥0∞)) *
            ENNReal.ofReal (Real.exp (-exposure (mkOlderEdges m (fun i => v i.castSucc))
              (v (Fin.last m))))) =
        ((rankWeight m (fun i => v i.castSucc) : ℝ≥0∞) *
          (1 + ((Finset.univ.filter fun j : Fin (m + 1) =>
            j < Fin.last m ∧ v (Fin.last m) < v j).card : ℝ≥0∞))) *
          (ENNReal.ofReal (Real.exp (-symExposure m (fun i => v i.castSucc))) *
            ENNReal.ofReal (Real.exp (-exposure (mkOlderEdges m (fun i => v i.castSucc))
              (v (Fin.last m))))) := by ring
    rw [hmul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -symExposure m (fun i => v i.castSucc) +
          -exposure (mkOlderEdges m (fun i => v i.castSucc)) (v (Fin.last m)) =
          -symExposure (m + 1) v by rw [symExposure_succ]; ring]
    congr 1
    unfold rankWeight
    rw [Fin.prod_univ_castSucc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [Nat.cast_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    have hbij : (Finset.univ.filter fun j : Fin m => j < k ∧ v k.castSucc < v j.castSucc).card =
        (Finset.univ.filter fun j : Fin (m + 1) => j < k.castSucc ∧ v k.castSucc < v j).card := by
      refine Finset.card_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hj.1, hj.2⟩
      · intro a _ b _ h; exact Fin.castSucc_injective m h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine Fin.lastCases (fun h => absurd h.1 (not_lt.mpr (Fin.le_last _)))
          (fun j hj => ?_) b hb
        exact ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, Fin.castSucc_lt_castSucc_iff.mp hj.1, hj.2⟩, rfl⟩
    rw [hbij]

private lemma symExposure_comp_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) (v : Fin m → ℝ) :
    symExposure m (v ∘ σ) = symExposure m v := by
  unfold symExposure
  congr 1
  · exact Equiv.sum_comp σ v
  · congr 1
    rw [← Equiv.sum_comp σ (fun i : Fin m => ∑ j ∈ Finset.univ.erase i, min (v i) (v j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (σ.injective h),
        Finset.mem_univ _⟩
    · intro a _ b _ h; exact σ.injective h
    · intro b hb
      exact ⟨σ.symm b, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hb).1 (by rw [← h, σ.apply_symm_apply]), Finset.mem_univ _⟩,
        σ.apply_symm_apply b⟩
    · intro _ _; rfl

private def chamber {m : ℕ} (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) :=
  {v | (∀ i, 0 < v i) ∧ ∀ i j : Fin m, i < j → v (σ j) < v (σ i)}

private lemma measurableSet_chamber {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurableSet (chamber σ) := by
  have hEq : chamber σ =
      (⋂ i : Fin m, {v : Fin m → ℝ | 0 < v i}) ∩
      ⋂ i : Fin m, ⋂ j : Fin m, {v : Fin m → ℝ | i < j → v (σ j) < v (σ i)} := by
    ext v; simp [chamber]
  rw [hEq]
  refine (MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  by_cases h : i < j
  · simp only [h, true_imp_iff]
    exact measurableSet_lt (measurable_pi_apply (σ j)) (measurable_pi_apply (σ i))
  · simp [h]

private def permInsRank {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin m) : ℕ :=
  1 + (Finset.univ.filter fun j : Fin m => j < k ∧ σ.symm j < σ.symm k).card

private def permWeight {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  ∏ k : Fin m, permInsRank σ k

private lemma rankWeight_eq_permWeight_of_mem_chamber {m : ℕ} {σ : Equiv.Perm (Fin m)}
    {v : Fin m → ℝ} (hv : v ∈ chamber σ) : rankWeight m v = permWeight σ := by
  unfold rankWeight permWeight permInsRank
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1; congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hjk, hlt⟩
    refine ⟨hjk, ?_⟩
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt'
    · exact (ne_of_lt hjk) (σ.symm.injective hEq.symm)
    · have := hv.2 (σ.symm k) (σ.symm j) hlt'
      simp only [Equiv.apply_symm_apply] at this
      linarith
  · rintro ⟨hjk, hlt⟩
    refine ⟨hjk, ?_⟩
    have := hv.2 (σ.symm j) (σ.symm k) hlt
    simpa only [Equiv.apply_symm_apply] using this

/-- Inverse of `p.succAbove : Fin m → Fin (m + 1)` on `{x : Fin (m + 1) | x ≠ p}`. -/
private def predSkip {m : ℕ} (p x : Fin (m + 1)) (h : x ≠ p) : Fin m :=
  if hlt : x < p then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by
    have hne : x.1 ≠ p.1 := fun heq => h (Fin.ext heq)
    have hgt : p.1 < x.1 := by omega
    omega⟩

private lemma predSkip_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    predSkip p (p.succAbove i) (Fin.succAbove_ne p i) = i := by
  ext
  unfold predSkip
  by_cases hlt : i.castSucc < p
  · have h1 : p.succAbove i = i.castSucc := Fin.succAbove_of_castSucc_lt p i hlt
    simp only [h1, hlt, ↓reduceDIte, Fin.val_castSucc]
  · have hge : p ≤ i.castSucc := not_lt.mp hlt
    have h1 : p.succAbove i = i.succ := Fin.succAbove_of_le_castSucc p i hge
    have h2 : ¬ i.succ < p := not_lt.mpr (le_trans hge (Fin.le_def.mpr (Nat.le_succ i.1)))
    simp only [h1, h2, ↓reduceDIte, Fin.val_succ, Nat.add_sub_cancel]

private lemma predSkip_congr {m : ℕ} {p x y : Fin (m + 1)} (hx : x ≠ p) (hy : y ≠ p)
    (hxy : x = y) : predSkip p x hx = predSkip p y hy := by
  subst hxy; rfl

private lemma succAbove_predSkip {m : ℕ} (p x : Fin (m + 1)) (h : x ≠ p) :
    p.succAbove (predSkip p x h) = x := by
  ext
  unfold predSkip
  have hne : x.1 ≠ p.1 := fun heq => h (Fin.ext heq)
  by_cases hlt : x < p
  · simp only [hlt, ↓reduceDIte]
    have hlt' : (⟨x.1, by omega⟩ : Fin m).castSucc < p := by
      exact Fin.lt_def.mpr (Fin.lt_def.mp hlt)
    rw [Fin.succAbove_of_castSucc_lt p _ hlt']
    rfl
  · simp only [hlt, ↓reduceDIte]
    have hgt : p.1 < x.1 := by
      have : p.1 ≤ x.1 := not_lt.mp hlt
      omega
    have hle : p ≤ (⟨x.1 - 1, by omega⟩ : Fin m).castSucc := by
      exact Fin.le_def.mpr (by dsimp; omega)
    rw [Fin.succAbove_of_le_castSucc p _ hle]
    simp only [Fin.val_succ]; omega

private def dropLastPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) :=
  let p := σ.symm (Fin.last m)
  { toFun := fun i =>
      (σ (p.succAbove i)).castPred (fun h => by
        have h' : p.succAbove i = p := σ.injective (by simpa [p] using h)
        exact Fin.succAbove_ne p i h')
    invFun := fun j =>
      predSkip p (σ.symm j.castSucc) (fun h =>
        Fin.castSucc_ne_last j (by simpa [p] using congrArg σ h))
    left_inv := fun i => by
      dsimp only
      refine (predSkip_congr _ (Fin.succAbove_ne p i) ?_).trans (predSkip_succAbove p i)
      rw [Fin.castSucc_castPred, σ.symm_apply_apply]
    right_inv := fun j => by
      dsimp only
      refine Fin.castSucc_injective m ?_
      rw [Fin.castSucc_castPred, succAbove_predSkip, σ.apply_symm_apply] }

/-- Lehmer-code bijection `Equiv.Perm (Fin m) ≃ ((k : Fin m) → Fin (k.1 + 1))` recording,
for each `k`, the number of earlier indices `j < k` with `σ.symm j < σ.symm k`. -/
private def permInsRankEquiv : ∀ m, Equiv.Perm (Fin m) ≃ ((k : Fin m) → Fin (k.1 + 1))
  | 0 =>
    { toFun := fun _ k => Fin.elim0 k
      invFun := fun _ => 1
      left_inv := fun σ => by ext k; exact Fin.elim0 k
      right_inv := fun f => by funext k; exact Fin.elim0 k }
  | m + 1 =>
    let dropLast : Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) :=
      { toFun := fun σ => (σ.symm (Fin.last m), dropLastPerm σ)
        invFun := fun ⟨p, τ⟩ =>
          { toFun := fun x =>
              if h : x = p then Fin.last m else (τ (predSkip p x h)).castSucc
            invFun := fun y =>
              Fin.lastCases p (fun j => p.succAbove (τ.symm j)) y
            left_inv := fun x => by
              by_cases h : x = p
              · subst h; simp
              · simp only [h, ↓reduceDIte, Fin.lastCases_castSucc, Equiv.symm_apply_apply]
                exact succAbove_predSkip p x h
            right_inv := fun y => by
              refine Fin.lastCases ?_ (fun j => ?_) y
              · simp
              · simp only [Fin.lastCases_castSucc, Fin.succAbove_ne p (τ.symm j), ↓reduceDIte,
                  predSkip_succAbove, Equiv.apply_symm_apply] }
        left_inv := fun σ => by
          ext x
          by_cases h : x = σ.symm (Fin.last m)
          · subst h; simp
          · simp only [Equiv.coe_fn_mk, h, ↓reduceDIte, dropLastPerm, Fin.castSucc_castPred]
            exact congrArg Fin.val (congrArg σ (succAbove_predSkip _ x h))
        right_inv := fun ⟨p, τ⟩ => by
          ext1
          · simp
          · ext i
            apply congrArg Fin.val
            apply Fin.castSucc_injective m
            simp only [dropLastPerm, Equiv.coe_fn_mk, Equiv.symm_mk, Fin.lastCases_last,
              Fin.castSucc_castPred, Fin.succAbove_ne p i, ↓reduceDIte, predSkip_succAbove] }
    dropLast.trans
      ((Equiv.prodCongr (Equiv.refl (Fin (m + 1))) (permInsRankEquiv m)).trans
        { toFun := fun ⟨p, f⟩ => Fin.lastCases p f
          invFun := fun g => (g (Fin.last m), fun i => g i.castSucc)
          left_inv := fun ⟨p, f⟩ => by
            ext1
            · simp
            · funext i; simp
          right_inv := fun g => by
            funext k
            refine Fin.lastCases ?_ (fun i => ?_) k <;> simp })

private lemma permInsRankEquiv_val (m : ℕ) (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    (permInsRankEquiv m σ k).1 + 1 = permInsRank σ k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    let p : Fin (m + 1) := σ.symm (Fin.last m)
    refine Fin.lastCases ?_ (fun i => ?_) k
    · -- `k = Fin.last m`: `(permInsRankEquiv (m+1) σ (Fin.last m)).1 = p.1`
      have hLHS : (permInsRankEquiv (m + 1) σ (Fin.last m)).1 = p.1 := by
        simp [permInsRankEquiv, p]
      rw [hLHS, permInsRank, add_comm]
      congr 1
      have hcard : (Finset.univ.filter fun j : Fin (m + 1) =>
          j < Fin.last m ∧ σ.symm j < p).card = p.1 := by
        have hbij : (Finset.univ.filter fun j : Fin (m + 1) =>
            j < Fin.last m ∧ σ.symm j < p).card =
            (Finset.univ.filter fun x : Fin (m + 1) => x < p).card := by
          refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
          · intro a _ b _ h; exact σ.symm.injective h
          · intro x hx
            have hxp : x < p := (Finset.mem_filter.mp hx).2
            have hne : σ x ≠ Fin.last m := fun h =>
              (ne_of_lt hxp) (by simpa [p] using congrArg σ.symm h)
            exact ⟨σ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_ne (Fin.le_last _) hne, by simpa using hxp⟩, σ.symm_apply_apply x⟩
        rw [hbij]
        have hset : (Finset.univ.filter fun x : Fin (m + 1) => x < p) = Finset.Iio p := by
          ext x; simp
        rw [hset, Fin.card_Iio]
      exact hcard.symm
    · -- `k = i.castSucc`: reduce to `ih` on `dropLastPerm σ`
      let τ : Equiv.Perm (Fin m) := dropLastPerm σ
      have hLHS : permInsRankEquiv (m + 1) σ i.castSucc = permInsRankEquiv m τ i := by
        simp [permInsRankEquiv, τ]
      rw [hLHS, ih τ i]
      unfold permInsRank
      congr 1
      refine Finset.card_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hj.1, ?_⟩
        have hlt := (Fin.succAbove_lt_succAbove_iff (p := p)).mpr hj.2
        have h1 : p.succAbove (τ.symm j) = σ.symm j.castSucc :=
          succAbove_predSkip p (σ.symm j.castSucc) (fun h =>
            Fin.castSucc_ne_last j (by simpa [p] using congrArg σ h))
        have h2 : p.succAbove (τ.symm i) = σ.symm i.castSucc :=
          succAbove_predSkip p (σ.symm i.castSucc) (fun h =>
            Fin.castSucc_ne_last i (by simpa [p] using congrArg σ h))
        rwa [h1, h2] at hlt
      · intro a _ b _ h; exact Fin.castSucc_injective m h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine Fin.lastCases (fun h => absurd h.1 (not_lt.mpr (Fin.le_last _)))
          (fun j hj => ?_) b hb
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          Fin.castSucc_lt_castSucc_iff.mp hj.1, ?_⟩, rfl⟩
        refine (Fin.succAbove_lt_succAbove_iff (p := p)).mp ?_
        have h1 : p.succAbove (τ.symm j) = σ.symm j.castSucc :=
          succAbove_predSkip p (σ.symm j.castSucc) (fun h =>
            Fin.castSucc_ne_last j (by simpa [p] using congrArg σ h))
        have h2 : p.succAbove (τ.symm i) = σ.symm i.castSucc :=
          succAbove_predSkip p (σ.symm i.castSucc) (fun h =>
            Fin.castSucc_ne_last i (by simpa [p] using congrArg σ h))
        rw [h1, h2]
        exact hj.2

private lemma sum_permWeight_eq (m : ℕ) :
    2 ^ m * ∑ σ : Equiv.Perm (Fin m), permWeight σ =
      ∏ k : Fin m, (k.1 + 1) * (k.1 + 2) := by
  have hsum : ∑ σ : Equiv.Perm (Fin m), permWeight σ =
      ∑ f : (k : Fin m) → Fin (k.1 + 1), ∏ k : Fin m, ((f k).1 + 1) := by
    calc ∑ σ : Equiv.Perm (Fin m), permWeight σ
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ k : Fin m, ((permInsRankEquiv m σ k).1 + 1) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          unfold permWeight
          exact Finset.prod_congr rfl fun k _ => (permInsRankEquiv_val m σ k).symm
      _ = ∑ f : (k : Fin m) → Fin (k.1 + 1), ∏ k : Fin m, ((f k).1 + 1) :=
          Equiv.sum_comp (permInsRankEquiv m)
            (fun f : (k : Fin m) → Fin (k.1 + 1) => ∏ k : Fin m, ((f k).1 + 1))
  have hprod_sum : (∑ f : (k : Fin m) → Fin (k.1 + 1), ∏ k : Fin m, ((f k).1 + 1)) =
      ∏ k : Fin m, ∑ x : Fin (k.1 + 1), (x.1 + 1) :=
    (Fintype.prod_sum (fun (k : Fin m) (x : Fin (k.1 + 1)) => x.1 + 1)).symm
  rw [hsum, hprod_sum, show (2 : ℕ) ^ m = ∏ _ : Fin m, 2 by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have htri : ∀ n : ℕ, 2 * ∑ x : Fin n, (x.1 + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihn]
      ring
  exact htri (k.1 + 1)

private lemma ae_vecL_mem_chamber_union (m : ℕ) :
    ∀ᵐ ω ∂treeMeasure, ∃ σ : Equiv.Perm (Fin m), vecL m ω ∈ chamber σ := by
  have hpos : ∀ᵐ ω ∂treeMeasure, ∀ i : Fin m, 0 < vecL m ω i := by
    rw [ae_iff]
    have hbad : MeasurableSet {u : Fin m → ℝ | ¬ ∀ i : Fin m, 0 < u i} := by
      have hEq : {u : Fin m → ℝ | ¬ ∀ i : Fin m, 0 < u i} =
          (⋂ i : Fin m, {u : Fin m → ℝ | 0 < u i})ᶜ := by ext u; simp
      rw [hEq]
      exact (MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (measurable_pi_apply i)).compl
    rw [show {ω : Clocks | ¬ ∀ i : Fin m, 0 < vecL m ω i} =
        vecL m ⁻¹' {u : Fin m → ℝ | ¬ ∀ i : Fin m, 0 < u i} from rfl,
      ← Measure.map_apply (measurable_vecL m) hbad, map_vecL_eq_withDensity m,
      withDensity_apply _ hbad]
    exact setLIntegral_eq_zero hbad fun u hu => by
      have hu' : ∃ i, ¬ 0 < u i := by by_contra h; push Not at h; exact hu h
      exact jointDensity_eq_zero_of_not_pos m u hu'
  have hinj : ∀ᵐ ω ∂treeMeasure, Function.Injective (vecL m ω) := by
    have hpair : ∀ i j : Fin m, i ≠ j → ∀ᵐ ω ∂treeMeasure, vecL m ω i ≠ vecL m ω j := by
      intro i j hne
      rw [ae_iff]
      have hdiag : MeasurableSet {u : Fin m → ℝ | u i = u j} :=
        isClosed_eq (continuous_apply i) (continuous_apply j) |>.measurableSet
      rw [show {ω : Clocks | ¬ vecL m ω i ≠ vecL m ω j} =
          vecL m ⁻¹' {u : Fin m → ℝ | u i = u j} from by ext ω; simp,
        ← Measure.map_apply (measurable_vecL m) hdiag, map_vecL_eq_withDensity m,
        withDensity_apply _ hdiag]
      -- Show `volume {u | u i = u j} = 0` by Fubini along coordinate `i`
      have hvol_zero : (Measure.pi fun _ : Fin m => (volume : Measure ℝ))
          {u : Fin m → ℝ | u i = u j} = 0 := by
        cases m with
        | zero => exact Fin.elim0 i
        | succ m' =>
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) i
          have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
            (fun _ : Fin (m' + 1) => (volume : Measure ℝ)) i).map_eq
          let j' : Fin m' := predSkip i j hne.symm
          have hj_eq : i.succAbove j' = j := succAbove_predSkip i j hne.symm
          let S : Set (ℝ × (Fin m' → ℝ)) := {p | p.1 = p.2 j'}
          have hS : MeasurableSet S := by
            change MeasurableSet {p : ℝ × (Fin m' → ℝ) | p.1 = p.2 j'}
            exact isClosed_eq (continuous_fst : Continuous (Prod.fst : ℝ × (Fin m' → ℝ) → ℝ))
              ((continuous_apply j').comp continuous_snd) |>.measurableSet
          have hpre : {u : Fin (m' + 1) → ℝ | u i = u j} = e ⁻¹' S := by
            ext u
            change u i = u j ↔ u i = u (i.succAbove j')
            rw [hj_eq]
          rw [hpre, ← Measure.map_apply e.measurable hS, hmp, Measure.prod_apply_symm hS]
          have hzero : ∀ w : Fin m' → ℝ,
              (volume : Measure ℝ) ((fun t : ℝ => (t, w)) ⁻¹' S) = 0 := fun w => by
            have h1 : (fun t : ℝ => (t, w)) ⁻¹' S = {w j'} := by ext t; simp [S]
            rw [h1]; simp
          simp [hzero]
      rw [Measure.restrict_eq_zero.mpr hvol_zero, lintegral_zero_measure]
    rw [ae_all_iff] at *
    have hall : ∀ᵐ ω ∂treeMeasure, ∀ i : Fin m, ∀ j : Fin m, i ≠ j → vecL m ω i ≠ vecL m ω j := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      by_cases hne : i ≠ j
      · filter_upwards [hpair i j hne] with ω hω _; exact hω
      · exact ae_of_all _ fun _ h => absurd h hne
    filter_upwards [hall] with ω hω i j hEq
    by_contra hne
    exact hω i j hne hEq
  filter_upwards [hpos, hinj] with ω hω_pos hω_inj
  -- Sort `Fin m` in strictly decreasing order of `vecL m ω`
  let σ : Equiv.Perm (Fin m) := (Tuple.sort (fun i : Fin m => OrderDual.toDual (vecL m ω i)))
  refine ⟨σ, hω_pos, fun i j hij => ?_⟩
  have hle : OrderDual.toDual (vecL m ω (σ i)) ≤ OrderDual.toDual (vecL m ω (σ j)) :=
    Tuple.monotone_sort (fun k : Fin m => OrderDual.toDual (vecL m ω k)) hij.le
  have hle' : vecL m ω (σ j) ≤ vecL m ω (σ i) := hle
  exact lt_of_le_of_ne hle' (fun hEq => (ne_of_lt hij) (σ.injective (hω_inj hEq)).symm)

private lemma treeMeasure_chamber (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    treeMeasure {ω | vecL m ω ∈ chamber σ} =
      ∏ k : Fin m, (2 * permInsRank σ k : ℝ≥0∞) / ((k.1 + 1) * (k.1 + 2)) := by
  let vol : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => (volume : Measure ℝ)
  let C : ℝ≥0∞ := ∫⁻ w in chamber (1 : Equiv.Perm (Fin m)),
    ENNReal.ofReal (Real.exp (-symExposure m w)) ∂vol
  have hch_eq : ∀ τ : Equiv.Perm (Fin m),
      treeMeasure {ω | vecL m ω ∈ chamber τ} = (permWeight τ : ℝ≥0∞) * C := by
    intro τ
    rw [show {ω : Clocks | vecL m ω ∈ chamber τ} = vecL m ⁻¹' chamber τ from rfl,
      ← Measure.map_apply (measurable_vecL m) (measurableSet_chamber τ),
      map_vecL_eq_withDensity m, withDensity_apply _ (measurableSet_chamber τ)]
    have hcongr : ∫⁻ v in chamber τ, jointDensity m v ∂vol =
        ∫⁻ v in chamber τ, (permWeight τ : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-symExposure m v)) ∂vol := by
      refine setLIntegral_congr_fun (measurableSet_chamber τ) fun v hv => ?_
      rw [jointDensity_eq_rankWeight_mul_exp m v hv.1, rankWeight_eq_permWeight_of_mem_chamber hv]
    have hsym_meas : Measurable (symExposure m) := by
      unfold symExposure
      exact (Finset.measurable_sum _ fun k _ => measurable_pi_apply k).add
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          Finset.measurable_sum _ fun j _ =>
            (measurable_pi_apply i).min (measurable_pi_apply j)))
    have hexp_meas : Measurable fun w : Fin m → ℝ =>
        ENNReal.ofReal (Real.exp (-symExposure m w)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hsym_meas.neg)
    rw [hcongr, lintegral_const_mul (permWeight τ : ℝ≥0∞) hexp_meas]
    congr 1
    -- Measure-preserving coordinate permutation `v ↦ v ∘ τ`
    have hmp : vol.map (fun v : Fin m → ℝ => v ∘ τ) = vol := by
      have := (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin m => (volume : Measure ℝ)) τ.symm).map_eq
      convert this using 2
      funext v i
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hpre : (fun v : Fin m → ℝ => v ∘ τ) ⁻¹' chamber (1 : Equiv.Perm (Fin m)) = chamber τ := by
      ext v
      simp only [mem_preimage, chamber, Equiv.Perm.one_apply]
      constructor
      · rintro ⟨hpos, hdec⟩
        exact ⟨fun i => by simpa using hpos (τ.symm i), hdec⟩
      · rintro ⟨hpos, hdec⟩
        exact ⟨fun i => hpos (τ i), hdec⟩
    dsimp only [C]
    nth_rw 2 [← hmp]
    rw [setLIntegral_map (measurableSet_chamber 1)
      (f := fun w : Fin m → ℝ => ENNReal.ofReal (Real.exp (-symExposure m w)))
      hexp_meas (Measurable.of_eval fun i => measurable_pi_apply (τ i)), hpre]
    refine setLIntegral_congr_fun (measurableSet_chamber τ) fun v _ => ?_
    rw [symExposure_comp_perm m τ v]
  -- Sum over all `τ : Equiv.Perm (Fin m)` equals `1`
  have hsum_one : ∑ τ : Equiv.Perm (Fin m), treeMeasure {ω | vecL m ω ∈ chamber τ} = 1 := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Equiv.Perm (Fin m))) :
        Set (Equiv.Perm (Fin m)))
        (fun τ => {ω : Clocks | vecL m ω ∈ chamber τ}) := by
      intro τ₁ _ τ₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      apply hne
      have hall : ∀ n : ℕ, ∀ (hn : n < m), τ₁ ⟨n, hn⟩ = τ₂ ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ihn =>
          intro hn
          by_contra hk
          let k : Fin m := ⟨n, hn⟩
          let j₁ := τ₁.symm (τ₂ k)
          let j₂ := τ₂.symm (τ₁ k)
          have hj₁ : k < j₁ := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with hEq | hlt'
            · exact hk (by simpa [j₁] using congrArg τ₁ hEq.symm)
            · have := ihn j₁.1 hlt' j₁.2
              have hEq2 : τ₂ j₁ = τ₂ k := by rw [← this]; simp [j₁]
              exact (ne_of_lt hlt') (τ₂.injective hEq2)
          have hj₂ : k < j₂ := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with hEq | hlt'
            · exact hk (by simpa [j₂] using congrArg τ₂ hEq)
            · have := ihn j₂.1 hlt' j₂.2
              have hEq1 : τ₁ j₂ = τ₁ k := by rw [this]; simp [j₂]
              exact (ne_of_lt hlt') (τ₁.injective hEq1)
          have ha := h1.2 k j₁ hj₁
          have hb := h2.2 k j₂ hj₂
          simp only [j₁, j₂, Equiv.apply_symm_apply] at ha hb
          linarith
      ext i
      exact congrArg Fin.val (hall i.1 i.2)
    rw [← measure_biUnion_finset hdisj
      (fun τ _ => (measurableSet_chamber τ).preimage (measurable_vecL m))]
    have hae : (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
        {ω : Clocks | vecL m ω ∈ chamber τ}) =ᵐ[treeMeasure] Set.univ := by
      filter_upwards [ae_vecL_mem_chamber_union m] with ω ⟨τ, hτ⟩
      simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨τ, hτ⟩
    rw [measure_congr hae, measure_univ]
  simp_rw [hch_eq] at hsum_one
  rw [← Finset.sum_mul, ← Nat.cast_sum] at hsum_one
  have hS_pos : 0 < ∑ τ : Equiv.Perm (Fin m), permWeight τ := by
    have h2 := sum_permWeight_eq m
    have hprod_pos : 0 < ∏ k : Fin m, (k.1 + 1) * (k.1 + 2) :=
      Finset.prod_pos fun k _ => by positivity
    nlinarith [pow_pos (show (0 : ℕ) < 2 by omega) m]
  have hC_eq : C = ((∑ τ : Equiv.Perm (Fin m), permWeight τ : ℕ) : ℝ≥0∞)⁻¹ := by
    have hne0 : ((∑ τ : Equiv.Perm (Fin m), permWeight τ : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr hS_pos.ne'
    have hnet : ((∑ τ : Equiv.Perm (Fin m), permWeight τ : ℕ) : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    rw [← ENNReal.mul_right_inj hne0 hnet, ENNReal.mul_inv_cancel hne0 hnet]
    exact hsum_one
  rw [hch_eq σ, hC_eq, ← div_eq_mul_inv]
  -- Simplify `(permWeight σ) / (∑ permWeight τ) = ∏ (2 * permInsRank σ k) / ((k+1)(k+2))`
  have h2m_ne0 : ((2 ^ m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h2m_net : ((2 ^ m : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_div_mul_left _ _ h2m_ne0 h2m_net, ← Nat.cast_mul, ← Nat.cast_mul,
    sum_permWeight_eq m]
  unfold permWeight
  have h2m_prod : ((2 ^ m : ℕ) : ℝ≥0∞) * ((∏ k : Fin m, permInsRank σ k : ℕ) : ℝ≥0∞) =
      ∏ k : Fin m, (2 * permInsRank σ k : ℝ≥0∞) := by
    rw [Nat.cast_prod, show ((2 ^ m : ℕ) : ℝ≥0∞) = ∏ _ : Fin m, (2 : ℝ≥0∞) by simp,
      ← Finset.prod_mul_distrib]
  rw [Nat.cast_mul, h2m_prod]
  rw [Nat.cast_prod]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
  congr 1
  have hprod_inv : ∀ (s : Finset (Fin m)) (g : Fin m → ℝ≥0∞),
      (∀ k ∈ s, g k ≠ 0 ∧ g k ≠ ⊤) → (∏ k ∈ s, g k)⁻¹ = ∏ k ∈ s, (g k)⁻¹ := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ihs =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ENNReal.mul_inv (Or.inl (hg a (Finset.mem_insert_self a s)).1)
          (Or.inl (hg a (Finset.mem_insert_self a s)).2),
        ihs (fun k hk => hg k (Finset.mem_insert_of_mem hk))]
  rw [← Finset.prod_mul_distrib]
  exact hprod_inv Finset.univ (fun k => ((k.1 : ℝ≥0∞) + 1) * ((k.1 : ℝ≥0∞) + 2))
    (fun k _ => ⟨mul_ne_zero (by positivity) (by positivity),
      ENNReal.mul_ne_top (by finiteness) (by finiteness)⟩)

/-! #### Independent insertion-rank process `(I_k)_{k ≥ 0}` -/

private noncomputable def insRank (k : ℕ) (ω : Clocks) : ℕ :=
  1 + ((Finset.range k).filter fun j => (attachment ω k).2 < (attachment ω j).2).card

private noncomputable def insProb (k r : ℕ) : ℝ≥0∞ :=
  if 1 ≤ r ∧ r ≤ k + 1 then (2 * r : ℝ≥0∞) / ((k + 1) * (k + 2)) else 0

private lemma measurable_insRank (k : ℕ) : Measurable (insRank k) := by
  unfold insRank
  have hcard : Measurable fun ω : Clocks =>
      ((Finset.range k).filter fun j => (attachment ω k).2 < (attachment ω j).2).card := by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_lt (measurable_attachment_snd k) (measurable_attachment_snd j))
        measurable_const measurable_const
  exact measurable_const.add hcard

private lemma insRank_eq_permInsRank_of_mem_chamber {m : ℕ} {σ : Equiv.Perm (Fin m)}
    {ω : Clocks} (hω : vecL m ω ∈ chamber σ) (k : Fin m) :
    insRank k.1 ω = permInsRank σ k := by
  unfold insRank permInsRank
  congr 1
  refine Finset.card_bij
    (fun j hj => ⟨j, lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) k.2⟩) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · have := congrArg Fin.val (σ.symm.injective hEq)
      dsimp at this; omega
    · have := hω.2 (σ.symm k) (σ.symm ⟨j, lt_trans hj.1 k.2⟩) hlt
      simp only [Equiv.apply_symm_apply, vecL] at this
      linarith [hj.2]
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb.1, ?_⟩, Fin.ext rfl⟩
    have := hω.2 (σ.symm b) (σ.symm k) hb.2
    simpa only [Equiv.apply_symm_apply, vecL] using this

private lemma treeMeasure_insRank_eq (m : ℕ) (r : Fin m → ℕ) :
    treeMeasure {ω | ∀ k : Fin m, insRank k.1 ω = r k} = ∏ k : Fin m, insProb k.1 (r k) := by
  by_cases hvalid : ∀ k : Fin m, 1 ≤ r k ∧ r k ≤ k.1 + 1
  · let f : (k : Fin m) → Fin (k.1 + 1) := fun k => ⟨r k - 1, by have := hvalid k; omega⟩
    let σ : Equiv.Perm (Fin m) := (permInsRankEquiv m).symm f
    have hσ_rank : ∀ k : Fin m, permInsRank σ k = r k := fun k => by
      have h1 := permInsRankEquiv_val m σ k
      have h2 : (permInsRankEquiv m σ k).1 = r k - 1 := by
        simp [σ, f]
      have h3 := (hvalid k).1
      omega
    have hae : ({ω : Clocks | ∀ k : Fin m, insRank k.1 ω = r k} : Set Clocks) =ᵐ[treeMeasure]
        {ω : Clocks | vecL m ω ∈ chamber σ} := by
      filter_upwards [ae_vecL_mem_chamber_union m] with ω ⟨τ, hτ⟩
      change (∀ k : Fin m, insRank k.1 ω = r k) ↔ vecL m ω ∈ chamber σ
      constructor
      · intro hr
        have hτ_eq : τ = σ := by
          apply (permInsRankEquiv m).injective
          funext k
          apply Fin.ext
          have h1 := permInsRankEquiv_val m τ k
          have h2 := insRank_eq_permInsRank_of_mem_chamber hτ k
          have h3 := hr k
          have h4 := hσ_rank k
          have h5 := permInsRankEquiv_val m σ k
          omega
        exact hτ_eq ▸ hτ
      · intro hσ k
        rw [insRank_eq_permInsRank_of_mem_chamber hσ k, hσ_rank k]
    rw [measure_congr hae, treeMeasure_chamber m σ]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [insProb, hvalid k, hσ_rank k]
  · push Not at hvalid
    obtain ⟨k, hk⟩ := hvalid
    have hempty : {ω : Clocks | ∀ i : Fin m, insRank i.1 ω = r i} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      have h1 := h k
      have hge : 1 ≤ insRank k.1 ω := Nat.le_add_right 1 _
      have hle : insRank k.1 ω ≤ k.1 + 1 := by
        unfold insRank
        have : ((Finset.range k.1).filter fun j =>
            (attachment ω k.1).2 < (attachment ω j).2).card ≤ k.1 :=
          (Finset.card_filter_le _ _).trans (by simp)
        omega
      by_cases h1r : 1 ≤ r k
      · have := hk h1r; omega
      · omega
    have hzero : insProb k.1 (r k) = 0 := by
      unfold insProb
      split_ifs with hc
      · exact absurd hc.2 (not_le.mpr (hk hc.1))
      · rfl
    rw [hempty, measure_empty, Finset.prod_eq_zero (Finset.mem_univ k) hzero]

private lemma sum_insProb_univ (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 (k + 1), insProb k r = 1 := by
  have hsum : ∑ r ∈ Finset.Icc 1 (k + 1), insProb k r =
      (∑ r ∈ Finset.Icc 1 (k + 1), (2 * r : ℝ≥0∞)) / ((k + 1 : ℝ≥0∞) * (k + 2)) := by
    rw [ENNReal.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp [insProb, (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2]
  rw [hsum]
  have hnum : ∑ r ∈ Finset.Icc 1 (k + 1), (2 * r : ℝ≥0∞) =
      ((k + 1 : ℝ≥0∞) * (k + 2)) := by
    have hnat : ∀ n : ℕ, ∑ r ∈ Finset.Icc 1 (n + 1), (2 * r) = (n + 1) * (n + 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        ring
    have hcast := congrArg (fun m : ℕ => (m : ℝ≥0∞)) (hnat k)
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcast
  rw [hnum]
  refine ENNReal.div_self ?_ ?_
  · exact mul_ne_zero (by positivity) (by positivity)
  · exact ENNReal.mul_ne_top (by finiteness) (by finiteness)

private lemma treeMeasure_insRank_le (n K : ℕ) (hK : K ≤ n + 1) :
    treeMeasure {ω | insRank n ω ≤ K} = (K * (K + 1) : ℝ≥0∞) / ((n + 1) * (n + 2)) := by
  -- Marginal of `insRank n` by summing `treeMeasure_insRank_eq (n + 1)` over the first `n` coords
  have hmarg : ∀ r : ℕ, treeMeasure {ω | insRank n ω = r} = insProb n r := by
    intro r
    let R : Finset (Fin n → ℕ) := Fintype.piFinset fun k : Fin n => Finset.Icc 1 (k.1 + 1)
    have hunion : {ω : Clocks | insRank n ω = r} =
        ⋃ f ∈ R, {ω : Clocks | ∀ k : Fin (n + 1), insRank k.1 ω = Fin.lastCases r f k} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · intro hr
        refine ⟨fun k : Fin n => insRank k.1 ω, ?_, fun k => ?_⟩
        · simp only [R, Fintype.mem_piFinset, Finset.mem_Icc]
          intro k
          refine ⟨Nat.le_add_right 1 _, ?_⟩
          unfold insRank
          have hle : ((Finset.range k.1).filter fun j =>
              (attachment ω k.1).2 < (attachment ω j).2).card ≤ k.1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          omega
        · refine Fin.lastCases ?_ (fun i => ?_) k
          · simp [hr]
          · simp
      · rintro ⟨f, _, hf⟩
        simpa using hf (Fin.last n)
    have hdisj : Set.PairwiseDisjoint (R : Set (Fin n → ℕ))
        (fun f => {ω : Clocks | ∀ k : Fin (n + 1), insRank k.1 ω = Fin.lastCases r f k}) := by
      intro f1 _ f2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      apply hne; funext i
      have ha := h1 i.castSucc
      have hb := h2 i.castSucc
      simp only [Fin.lastCases_castSucc] at ha hb
      exact ha.symm.trans hb
    have hmeas_f : ∀ f ∈ R, MeasurableSet
        {ω : Clocks | ∀ k : Fin (n + 1), insRank k.1 ω = Fin.lastCases r f k} := fun f _ => by
      have hEq : {ω : Clocks | ∀ k : Fin (n + 1), insRank k.1 ω = Fin.lastCases r f k} =
          ⋂ k : Fin (n + 1), insRank k.1 ⁻¹' {Fin.lastCases r f k} := by ext ω; simp
      rw [hEq]
      exact MeasurableSet.iInter fun k =>
        (MeasurableSet.singleton _).preimage (measurable_insRank k.1)
    rw [hunion, measure_biUnion_finset hdisj hmeas_f]
    simp_rw [treeMeasure_insRank_eq (n + 1)]
    have hsplit : ∀ f : Fin n → ℕ,
        ∏ k : Fin (n + 1), insProb k.1 (Fin.lastCases r f k) =
          (∏ k : Fin n, insProb k.1 (f k)) * insProb n r := by
      intro f
      rw [Fin.prod_univ_castSucc]
      simp
    simp_rw [hsplit, ← Finset.sum_mul]
    have hR_sum : ∑ f ∈ R, ∏ k : Fin n, insProb k.1 (f k) = 1 := by
      rw [← Finset.prod_univ_sum (t := fun k : Fin n => Finset.Icc 1 (k.1 + 1))
        (f := fun k r => insProb k.1 r)]
      refine Finset.prod_eq_one fun k _ => sum_insProb_univ k.1
    rw [hR_sum, one_mul]
  have hunion : {ω : Clocks | insRank n ω ≤ K} =
      ⋃ r ∈ Finset.Icc 1 K, {ω : Clocks | insRank n ω = r} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · intro hle
      exact ⟨insRank n ω, ⟨Nat.le_add_right 1 _, hle⟩, rfl⟩
    · rintro ⟨r, ⟨_, hle⟩, rfl⟩; exact hle
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ)
      (fun r => {ω : Clocks | insRank n ω = r}) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  rw [hunion, measure_biUnion_finset hdisj (fun r _ =>
    (MeasurableSet.singleton r).preimage (measurable_insRank n))]
  simp_rw [hmarg]
  have hsum : ∑ r ∈ Finset.Icc 1 K, insProb n r =
      (∑ r ∈ Finset.Icc 1 K, (2 * r : ℝ≥0∞)) / ((n + 1 : ℝ≥0∞) * (n + 2)) := by
    rw [ENNReal.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h1 := (Finset.mem_Icc.mp hr).1
    have h2 := (Finset.mem_Icc.mp hr).2
    simp [insProb, h1, h2.trans hK]
  rw [hsum]
  congr 1
  have hnat : ∀ M : ℕ, ∑ r ∈ Finset.Icc 1 M, (2 * r) = M * (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  have hcast := congrArg (fun m : ℕ => (m : ℝ≥0∞)) (hnat K)
  simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcast

/-- The raw lengths are distinct and every tail attains its maximum almost surely.
Thus the default in `suffixPeak` never affects the record law. -/
public theorem provisional_lengths_regular : ∀ᵐ ω ∂treeMeasure,
    let L := fun n => (attachment ω n).2
    Function.Injective L ∧ ∀ k : ℕ, ∃ m, k ≤ m ∧ ∀ j, k ≤ j → L j ≤ L m := by
  have hinj : ∀ᵐ ω ∂treeMeasure, Function.Injective (fun n => (attachment ω n).2) := by
    have hall : ∀ᵐ ω ∂treeMeasure, ∀ m : ℕ, Function.Injective (vecL m ω) := by
      rw [ae_all_iff]
      intro m
      filter_upwards [ae_vecL_mem_chamber_union m] with ω ⟨σ, hσ⟩ i j hEq
      by_contra hne
      rcases lt_or_gt_of_ne (show σ.symm i ≠ σ.symm j from fun h => hne (σ.symm.injective h)) with
        hlt | hgt
      · have := hσ.2 (σ.symm i) (σ.symm j) hlt
        simp only [Equiv.apply_symm_apply] at this
        linarith
      · have := hσ.2 (σ.symm j) (σ.symm i) hgt
        simp only [Equiv.apply_symm_apply] at this
        linarith
    filter_upwards [hall] with ω hω i j hEq
    have h1 : (⟨i, by omega⟩ : Fin (max i j + 1)) = ⟨j, by omega⟩ :=
      @hω (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ hEq
    exact congrArg Fin.val h1
  have hmax : ∀ᵐ ω ∂treeMeasure,
      ∀ k : ℕ, ∃ m, k ≤ m ∧ ∀ j, k ≤ j → (attachment ω j).2 ≤ (attachment ω m).2 := by
    rw [ae_all_iff]
    intro k
    -- First Borel–Cantelli on `E n := {ω | insRank n ω ≤ k + 1}`
    let E : ℕ → Set Clocks := fun n => {ω | insRank n ω ≤ k + 1}
    have hsum_lt : ∑' n : ℕ, treeMeasure (E n) ≠ ⊤ := by
      have hle : ∀ n : ℕ, treeMeasure (E n) ≤
          ((k + 1) * (k + 2) : ℝ≥0∞) * ENNReal.ofReal (1 / ((n + 1 : ℝ) * (n + 2))) := by
        intro n
        by_cases hn : k ≤ n
        · rw [treeMeasure_insRank_le n (k + 1) (by omega)]
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
            ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num),
            ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
            mul_one_div]
          push_cast
          ring_nf
          exact le_rfl
        · refine (measure_mono (Set.subset_univ _)).trans ?_
          rw [measure_univ]
          have h1 : (1 : ℝ≥0∞) ≤ ((k + 1) * (k + 2) : ℝ≥0∞) *
              ENNReal.ofReal (1 / ((n + 1 : ℝ) * (n + 2))) := by
            have hreal : (1 : ℝ) ≤ ((k + 1) * (k + 2) : ℝ) * (1 / ((n + 1 : ℝ) * (n + 2))) := by
              have hnk : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
              rw [mul_one_div, le_div_iff₀ (by positivity)]
              nlinarith
            calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
              _ ≤ ENNReal.ofReal (((k + 1) * (k + 2) : ℝ) * (1 / ((n + 1 : ℝ) * (n + 2)))) :=
                  ENNReal.ofReal_le_ofReal hreal
              _ = _ := by
                  rw [ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  norm_cast
          exact h1
      have htelesc : ∑' n : ℕ, ENNReal.ofReal (1 / ((n + 1 : ℝ) * (n + 2))) = 1 := by
        have hsum : HasSum (fun n : ℕ => 1 / ((n + 1 : ℝ) * (n + 2))) 1 := by
          have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n + 1 : ℝ) * (n + 2))) =
              1 - 1 / (N + 1 : ℝ) := by
            intro N
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast
              field_simp
              ring
          rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
          simp_rw [hpart]
          have ht0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub ht0
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq,
          ENNReal.ofReal_one]
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
      rw [ENNReal.tsum_mul_left, htelesc, mul_one]
      finiteness
    have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsum_lt
    have hev : ∀ᵐ ω ∂treeMeasure, ∀ᶠ n in atTop, k + 1 < insRank n ω := by
      have : ∀ᵐ ω ∂treeMeasure, ω ∉ limsup E atTop := by
        rw [ae_iff]; simpa using hbc
      filter_upwards [this] with ω hω
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion, not_forall,
        not_exists, E, mem_ofPred_eq, not_le] at hω
      obtain ⟨N, hN⟩ := hω
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => hN n hn⟩
    filter_upwards [hev] with ω hω
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hω
    let M := max k N
    have hne : (Finset.Icc k M).Nonempty := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left k N⟩⟩
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.Icc k M)
      (fun j => (attachment ω j).2) hne
    refine ⟨m, (Finset.mem_Icc.mp hm_mem).1, fun j hj => ?_⟩
    induction j using Nat.strong_induction_on with
    | ind j ihj =>
      by_cases hle : j ≤ M
      · exact hm_max j (Finset.mem_Icc.mpr ⟨hj, hle⟩)
      · -- `j > M ≥ N`: `insRank j ω > k + 1`, so some `r ∈ [k, j)` has `L j < L r`
        have hjN : N ≤ j := by omega
        have hgt : k + 1 < insRank j ω := hN j hjN
        have hcard_gt : k < ((Finset.range j).filter fun r =>
            (attachment ω j).2 < (attachment ω r).2).card := by
          unfold insRank at hgt; omega
        have hex : ∃ r ∈ (Finset.range j).filter (fun r =>
            (attachment ω j).2 < (attachment ω r).2), k ≤ r := by
          by_contra hnone
          push Not at hnone
          have hsub : ((Finset.range j).filter fun r =>
              (attachment ω j).2 < (attachment ω r).2) ⊆ Finset.range k := by
            intro r hr; exact Finset.mem_range.mpr (hnone r hr)
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
          omega
        obtain ⟨r, hr, hkr⟩ := hex
        have hr_lt : r < j := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hr_gt : (attachment ω j).2 < (attachment ω r).2 := (Finset.mem_filter.mp hr).2
        exact hr_gt.le.trans (ihj r hr_lt hkr)
  filter_upwards [hinj, hmax] with ω h1 h2
  exact ⟨h1, h2⟩

/-! ### Section 4: `record_chain_law` -/

private noncomputable def insRankOf (L : ℕ → ℝ) (k : ℕ) : ℕ :=
  1 + ((Finset.range k).filter fun j => L k < L j).card

private lemma insRank_eq_insRankOf (k : ℕ) (ω : Clocks) :
    insRank k ω = insRankOf (fun n => (attachment ω n).2) k := rfl

private lemma suffixPeak_iff_insRank {L : ℕ → ℝ} (hinj : Function.Injective L)
    {k m : ℕ} (hkm : k ≤ m) :
    (∀ j, k ≤ j → j ≠ m → L j < L m) ↔
      (∀ j, k ≤ j → j < m → insRankOf L m ≤ insRankOf L j) ∧
      (∀ j, m < j → insRankOf L m < insRankOf L j) := by
  constructor
  · intro hmax
    constructor
    · intro j hkj hjm
      unfold insRankOf
      refine Nat.add_le_add_left (Finset.card_le_card fun u hu => ?_) 1
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      have huk : u < k := by
        by_contra hku; push Not at hku
        have := hmax u hku (ne_of_lt hu.1)
        linarith [hu.2]
      exact ⟨lt_of_lt_of_le huk hkj, lt_trans (hmax j hkj (ne_of_lt hjm)) hu.2⟩
    · intro j hmj
      unfold insRankOf
      have hsub : insert m ((Finset.range m).filter fun u => L m < L u) ⊆
          (Finset.range j).filter fun u => L j < L u := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hu ⊢
        rcases hu with rfl | ⟨hum, hmu⟩
        · exact ⟨hmj, hmax j (le_trans hkm hmj.le) (ne_of_gt hmj)⟩
        · exact ⟨lt_trans hum hmj, lt_trans (hmax j (le_trans hkm hmj.le) (ne_of_gt hmj)) hmu⟩
      have hnot : m ∉ (Finset.range m).filter fun u => L m < L u := by simp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hcard
      omega
  · rintro ⟨hbefore, hafter⟩
    have hlt_before : ∀ j, k ≤ j → j < m → L j < L m := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hkj₀, hj₀m, hle₀⟩ := hnot
      have hne : (Finset.Ico k m).Nonempty := ⟨j₀, Finset.mem_Ico.mpr ⟨hkj₀, hj₀m⟩⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := Finset.exists_max_image (Finset.Ico k m) L hne
      have hkjstar : k ≤ jstar := (Finset.mem_Ico.mp hjstar_mem).1
      have hjstarm : jstar < m := (Finset.mem_Ico.mp hjstar_mem).2
      have hLm_lt : L m < L jstar := by
        have hle : L j₀ ≤ L jstar := hjstar_max j₀ (Finset.mem_Ico.mpr ⟨hkj₀, hj₀m⟩)
        exact lt_of_le_of_ne (hle₀.trans hle) (fun hEq => (ne_of_lt hjstarm) (hinj hEq.symm))
      have hsub : insert jstar ((Finset.range jstar).filter fun u => L jstar < L u) ⊆
          (Finset.range m).filter fun u => L m < L u := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hu ⊢
        rcases hu with rfl | ⟨hu1, hu2⟩
        · exact ⟨hjstarm, hLm_lt⟩
        · exact ⟨lt_trans hu1 hjstarm, lt_trans hLm_lt hu2⟩
      have hnot_in : jstar ∉ (Finset.range jstar).filter fun u => L jstar < L u := by simp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot_in] at hcard
      have := hbefore jstar hkjstar hjstarm
      unfold insRankOf at this
      omega
    have hlt_after : ∀ j, m < j → L j < L m := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        intro hmj
        by_contra hge
        push Not at hge
        have hLm_lt : L m < L j := lt_of_le_of_ne hge (fun hEq => (ne_of_gt hmj) (hinj hEq.symm))
        have hsub : ((Finset.range j).filter fun u => L j < L u) ⊆
            (Finset.range m).filter fun u => L m < L u := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
          refine ⟨?_, lt_trans hLm_lt hu.2⟩
          by_contra hmu; push Not at hmu
          rcases eq_or_lt_of_le hmu with rfl | hlt
          · linarith
          · linarith [ihj u hu.1 hlt]
        have hcard := Finset.card_le_card hsub
        have := hafter j hmj
        unfold insRankOf at this
        omega
    intro j hkj hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_before j hkj hlt
    · exact hlt_after j hgt

private lemma record_regular_order {L : ℕ → ℝ}
    (hinj : Function.Injective L)
    (hmax : ∀ k : ℕ, ∃ m, k ≤ m ∧ ∀ j, k ≤ j → L j ≤ L m) :
    (recordOf L 0).1 = 1 ∧ ∀ i,
      (recordOf L i).1 < (recordOf L i).2 ∧
      (recordOf L i).1 < (recordOf L (i + 1)).1 ∧
      (recordOf L (i + 1)).1 ≤ (recordOf L i).2 ∧
      (recordOf L i).2 < (recordOf L (i + 1)).2 := by
  have hpeak_spec : ∀ k : ℕ, k ≤ suffixPeak L k ∧ ∀ j, k ≤ j → L j ≤ L (suffixPeak L k) :=
    fun k => by
    obtain ⟨m, hkm, hm⟩ := hmax k
    exact suffixPeak_spec hkm hm
  have hpeak_strict : ∀ k : ℕ, ∀ j, k ≤ j → j ≠ suffixPeak L k → L j < L (suffixPeak L k) :=
    fun k j hkj hne =>
      lt_of_le_of_ne ((hpeak_spec k).2 j hkj) (fun hEq => hne (hinj hEq))
  constructor
  · have h0 : ∀ j < peakIndex L 0, ¬ L (peakIndex L 0) < L j := fun j hj =>
      not_lt.mpr ((hpeak_spec 0).2 j (Nat.zero_le j))
    have hempty : (Finset.range (peakIndex L 0)).filter (fun j => L (peakIndex L 0) < L j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      exact h0 j
    simp [recordOf, hempty]
  · intro i
    refine ⟨rank_lt_arrival L i, ?_, ?_, ?_⟩
    · -- `(recordOf L i).1 < (recordOf L (i + 1)).1`
      have hgt : peakIndex L i < peakIndex L (i + 1) := by
        have := (hpeak_spec (peakIndex L i + 1)).1
        exact Nat.lt_of_succ_le this
      have hmax_i : ∀ j, peakIndex L i ≤ j → j ≠ peakIndex L i → L j < L (peakIndex L i) := by
        cases i with
        | zero => exact fun j _ hne => hpeak_strict 0 j (Nat.zero_le j) hne
        | succ i' =>
          intro j hj hne
          exact hpeak_strict (peakIndex L i' + 1) j
            ((hpeak_spec (peakIndex L i' + 1)).1.trans hj) hne
      have hlt := ((suffixPeak_iff_insRank hinj le_rfl).1 hmax_i).2 (peakIndex L (i + 1)) hgt
      exact hlt
    · -- `(recordOf L (i + 1)).1 ≤ (recordOf L i).2`
      have hsub : (Finset.range (peakIndex L (i + 1))).filter
          (fun j => L (peakIndex L (i + 1)) < L j) ⊆ Finset.range (peakIndex L i + 1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        by_contra hge; push Not at hge
        have hle : L j ≤ L (peakIndex L (i + 1)) := (hpeak_spec (peakIndex L i + 1)).2 j hge
        linarith [hj.2]
      have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range (peakIndex L i + 1))
      change 1 + _ ≤ peakIndex L i + 2
      omega
    · -- `(recordOf L i).2 < (recordOf L (i + 1)).2`
      have hle : peakIndex L i + 1 ≤ peakIndex L (i + 1) := (hpeak_spec (peakIndex L i + 1)).1
      change peakIndex L i + 2 < peakIndex L (i + 1) + 2
      omega

private lemma measurable_of_preimage_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] {f : α → β}
    (hf : ∀ b : β, MeasurableSet (f ⁻¹' {b})) : Measurable f := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun b _ => hf b

private lemma measurable_suffixPeak (k : ℕ) :
    Measurable fun ω : Clocks => suffixPeak (fun n => (attachment ω n).2) k := by
  refine measurable_of_preimage_singleton fun m => ?_
  let L : Clocks → ℕ → ℝ := fun ω n => (attachment ω n).2
  have hAtt : MeasurableSet {ω : Clocks | ∃ m', k ≤ m' ∧ ∀ j, k ≤ j → L ω j ≤ L ω m'} := by
    have hEq : {ω : Clocks | ∃ m', k ≤ m' ∧ ∀ j, k ≤ j → L ω j ≤ L ω m'} =
        ⋃ m' : ℕ, ⋃ (_ : k ≤ m'), ⋂ j : ℕ, ⋂ (_ : k ≤ j), {ω | L ω j ≤ L ω m'} := by
      ext ω; simp
    rw [hEq]
    exact MeasurableSet.iUnion fun m' => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_attachment_snd j) (measurable_attachment_snd m')
  have hIsMax : ∀ m' : ℕ, MeasurableSet {ω : Clocks | k ≤ m' ∧ ∀ j, k ≤ j → L ω j ≤ L ω m'} :=
    fun m' => by
      have hEq : {ω : Clocks | k ≤ m' ∧ ∀ j, k ≤ j → L ω j ≤ L ω m'} =
          {ω | k ≤ m'} ∩ ⋂ j : ℕ, ⋂ (_ : k ≤ j), {ω | L ω j ≤ L ω m'} := by
        ext ω; simp
      rw [hEq]
      exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ =>
          measurableSet_le (measurable_attachment_snd j) (measurable_attachment_snd m'))
  have hEq : (fun ω : Clocks => suffixPeak (L ω) k) ⁻¹' {m} =
      ({ω | ∃ m', k ≤ m' ∧ ∀ j, k ≤ j → L ω j ≤ L ω m'} ∩
        ({ω | k ≤ m ∧ ∀ j, k ≤ j → L ω j ≤ L ω m} ∩
          ⋂ m' < m, {ω | k ≤ m' ∧ ∀ j, k ≤ j → L ω j ≤ L ω m'}ᶜ)) ∪
      ({ω | ∃ m', k ≤ m' ∧ ∀ j, k ≤ j → L ω j ≤ L ω m'}ᶜ ∩ {ω | k = m}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
      mem_iInter, mem_ofPred_eq]
    unfold suffixPeak
    classical
    split_ifs with h
    · simp only [h, true_and, not_true_eq_false, false_and, or_false]
      rw [Nat.find_eq_iff]
    · simp only [h, false_and, not_false_eq_true, true_and, false_or]
  rw [hEq]
  exact (hAtt.inter ((hIsMax m).inter (MeasurableSet.iInter fun m' =>
    MeasurableSet.iInter fun _ => (hIsMax m').compl))).union
    (hAtt.compl.inter (MeasurableSet.const _))

private lemma measurable_peakIndex (i : ℕ) :
    Measurable fun ω : Clocks => peakIndex (fun n => (attachment ω n).2) i := by
  induction i with
  | zero => exact measurable_suffixPeak 0
  | succ i ih =>
    refine measurable_of_preimage_singleton fun m => ?_
    have hEq : (fun ω : Clocks => peakIndex (fun n => (attachment ω n).2) (i + 1)) ⁻¹' {m} =
        ⋃ k : ℕ, ({ω | peakIndex (fun n => (attachment ω n).2) i = k} ∩
          {ω | suffixPeak (fun n => (attachment ω n).2) (k + 1) = m}) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
        peakIndex]
      constructor
      · intro h; exact ⟨peakIndex (fun n => (attachment ω n).2) i, rfl, h⟩
      · rintro ⟨k, rfl, h⟩; exact h
    rw [hEq]
    exact MeasurableSet.iUnion fun k =>
      ((MeasurableSet.singleton k).preimage ih).inter
        ((MeasurableSet.singleton m).preimage (measurable_suffixPeak (k + 1)))

private lemma measurable_record (i : ℕ) : Measurable (record i) := by
  refine measurable_of_preimage_singleton fun z => ?_
  have hEq : record i ⁻¹' {z} =
      ⋃ p : ℕ, ({ω | peakIndex (fun n => (attachment ω n).2) i = p} ∩
        {ω | insRank p ω = z.1 ∧ p + 2 = z.2}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
      record, recordOf, insRank]
    constructor
    · intro h
      refine ⟨peakIndex (fun n => (attachment ω n).2) i, rfl, ?_, ?_⟩
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · rintro ⟨p, hp, h1, h2⟩
      rw [hp]
      exact Prod.ext h1 h2
  rw [hEq]
  exact MeasurableSet.iUnion fun p =>
    ((MeasurableSet.singleton p).preimage (measurable_peakIndex i)).inter
      (((MeasurableSet.singleton z.1).preimage (measurable_insRank p)).inter
        (MeasurableSet.const _))

/-! #### Tail probabilities of the independent insertion-rank process -/

private noncomputable def tailProbReal (M r : ℕ) : ℝ :=
  ((M.factorial : ℝ) * (M + 1).factorial) /
    (((M - r).factorial : ℝ) * (M + 1 + r).factorial)

private lemma tailProbReal_pos (M r : ℕ) : 0 < tailProbReal M r := by
  unfold tailProbReal
  positivity

private lemma tailProbReal_zero (M : ℕ) : tailProbReal M 0 = 1 := by
  unfold tailProbReal
  have h1 : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have h2 : ((M + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M + 1))
  simp [h1, h2]

private lemma tailProbReal_one (M : ℕ) (hM : 1 ≤ M) :
    tailProbReal M 1 = (M : ℝ) / (M + 2) := by
  unfold tailProbReal
  have hM1 : M = (M - 1) + 1 := by omega
  have hf1 : (M.factorial : ℝ) = M * ((M - 1).factorial : ℝ) := by
    conv_lhs => rw [hM1, Nat.factorial_succ]
    have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hM1
      simpa [Nat.cast_add, Nat.cast_one] using this.symm
    push_cast; rw [hcast]
  have hf2 : ((M + 1 + 1).factorial : ℝ) = (M + 2) * ((M + 1).factorial : ℝ) := by
    rw [show M + 1 + 1 = (M + 1) + 1 from rfl, Nat.factorial_succ]
    push_cast; ring
  rw [hf1, hf2]
  have hne1 : ((M - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((M + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (M + 2 : ℝ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]

private lemma tailProbReal_step (K r : ℕ) (hKr : r ≤ K) :
    tailProbReal K r / tailProbReal (K + 1) r =
      (((K + 1 - r : ℕ) : ℝ) * (K + 2 + r)) / (((K + 1 : ℕ) : ℝ) * (K + 2)) := by
  unfold tailProbReal
  have hsub : K + 1 - r = (K - r) + 1 := by omega
  have hf1 : ((K + 1).factorial : ℝ) = (K + 1 : ℝ) * (K.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((K + 1 + 1).factorial : ℝ) = (K + 2 : ℝ) * ((K + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf3 : ((K + 1 - r).factorial : ℝ) = ((K + 1 - r : ℕ) : ℝ) * ((K - r).factorial : ℝ) := by
    rw [hsub, Nat.factorial_succ]; push_cast; rfl
  have hf4 : ((K + 1 + 1 + r).factorial : ℝ) =
      (K + 2 + r : ℝ) * ((K + 1 + r).factorial : ℝ) := by
    rw [show K + 1 + 1 + r = (K + 1 + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [hf2, hf3, hf4, hf1]
  have h1 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((K - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((K + 1 + r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (K + 1 : ℝ) ≠ 0 := by positivity
  have h5 : (K + 2 : ℝ) ≠ 0 := by positivity
  have h6 : (K + 2 + r : ℝ) ≠ 0 := by positivity
  have h7 : ((K + 1 - r : ℕ) : ℝ) ≠ 0 := by
    have : 0 < K + 1 - r := by omega
    positivity
  push_cast
  field_simp [h1, h2, h3, h4, h5, h6, h7]

private lemma tailProbReal_eq_prod (K r : ℕ) (hKr : r ≤ K) :
    tailProbReal K r = ∏ j ∈ Finset.range r, (((K - r + 1 + j : ℕ) : ℝ) / (K + 2 + j)) := by
  induction r with
  | zero => simp [tailProbReal_zero]
  | succ r ih =>
    have hKr' : r ≤ K := Nat.le_of_succ_le hKr
    have hprod_shift : ∏ j ∈ Finset.range (r + 1),
          (((K - (r + 1) + 1 + j : ℕ) : ℝ) / (K + 2 + j)) =
        (((K - r : ℕ) : ℝ) / (K + 2 + r)) *
          ∏ j ∈ Finset.range r, (((K - r + 1 + j : ℕ) : ℝ) / (K + 2 + j)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.add_zero]
      have h0 : K - (r + 1) + 1 = K - r := by omega
      rw [h0]
      have hrec : ∀ n : ℕ,
          (∏ j ∈ Finset.range n, (((K - r + (j + 1) : ℕ) : ℝ) / (K + 2 + (j + 1 : ℕ)))) *
            (((K - r : ℕ) : ℝ) / (K + 2 + (0 : ℕ))) =
          (((K - r : ℕ) : ℝ) / (K + 2 + n)) *
            ∏ j ∈ Finset.range n, (((K - r + 1 + j : ℕ) : ℝ) / (K + 2 + j)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have heq1 : K - r + (n + 1) = K - r + 1 + n := by omega
          rw [heq1]
          have hmul : (∏ x ∈ Finset.range n,
                (((K - r + (x + 1) : ℕ) : ℝ) / (K + 2 + (x + 1 : ℕ)))) *
                (((K - r + 1 + n : ℕ) : ℝ) / (K + 2 + (n + 1 : ℕ))) *
                (((K - r : ℕ) : ℝ) / (K + 2 + (0 : ℕ))) =
              ((∏ x ∈ Finset.range n,
                (((K - r + (x + 1) : ℕ) : ℝ) / (K + 2 + (x + 1 : ℕ)))) *
                (((K - r : ℕ) : ℝ) / (K + 2 + (0 : ℕ)))) *
                (((K - r + 1 + n : ℕ) : ℝ) / (K + 2 + (n + 1 : ℕ))) := by ring
          rw [hmul, ihn]
          push_cast
          have hne1 : (K + 2 + n : ℝ) ≠ 0 := by positivity
          have hne2 : (K + 2 + (n + 1) : ℝ) ≠ 0 := by positivity
          field_simp [hne1, hne2]
      exact hrec r
    rw [hprod_shift, ← ih hKr']
    unfold tailProbReal
    have h1 : K - r = (K - (r + 1)) + 1 := by omega
    have hf1 : ((K - r).factorial : ℝ) = ((K - r : ℕ) : ℝ) * ((K - (r + 1)).factorial : ℝ) := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      have hcast : ((K - (r + 1) : ℕ) : ℝ) + 1 = ((K - r : ℕ) : ℝ) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) h1
        simpa [Nat.cast_add, Nat.cast_one] using this.symm
      push_cast; rw [hcast]
    have hf2 : ((K + 1 + (r + 1)).factorial : ℝ) =
        (K + 2 + r : ℝ) * ((K + 1 + r).factorial : ℝ) := by
      rw [show K + 1 + (r + 1) = (K + 1 + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2]
    have hne1 : ((K - (r + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((K + 1 + r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((K - r : ℕ) : ℝ) ≠ 0 := by
      have : 0 < K - r := by omega
      positivity
    have hne4 : (K + 2 + r : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3, hne4]

private lemma tendsto_tailProbReal (M r : ℕ) :
    Tendsto (fun d : ℕ => tailProbReal (M + d) r) atTop (𝓝 1) := by
  have hev : ∀ᶠ d : ℕ in atTop,
      tailProbReal (M + d) r =
        ∏ j ∈ Finset.range r, (1 - (r + 1 : ℝ) / (M + d + 2 + j : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨r, fun d hd => ?_⟩
    rw [tailProbReal_eq_prod (M + d) r (by omega)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hsub : ((M + d - r + 1 + j : ℕ) : ℝ) = (M + d + 2 + j : ℝ) - (r + 1 : ℝ) := by
      have : r ≤ M + d := by omega
      have hcast : ((M + d - r : ℕ) : ℝ) = ((M + d : ℕ) : ℝ) - r := Nat.cast_sub this
      push_cast at hcast ⊢; linarith
    rw [hsub]
    push_cast
    have hpos : (M + d + 2 + j : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  rw [tendsto_congr' hev]
  have hprod_tend : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℝ),
      (∀ j ∈ s, Tendsto (fun d => f j d) atTop (𝓝 1)) →
      Tendsto (fun d => ∏ j ∈ s, f j d) atTop (𝓝 1) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ihs =>
      simp_rw [Finset.prod_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).mul
        (ihs fun j hj => hf j (Finset.mem_insert_of_mem hj))
  refine hprod_tend (Finset.range r) _ fun j _ => ?_
  have ht0 : Tendsto (fun d : ℕ => (r + 1 : ℝ) / ((M + 2 + j : ℕ) + (d : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun d : ℕ => (1 : ℝ) / ((d : ℝ) + (M + 2 + j : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
    have hmul := tendsto_const_nhds (x := (r + 1 : ℝ)) |>.mul hinv
    simp only [mul_zero] at hmul
    refine hmul.congr fun d => ?_
    push_cast; ring
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht0
  simp only [sub_zero] at hsub
  refine hsub.congr fun d => ?_
  push_cast; ring

private lemma treeMeasure_insRank_past_and_window (M N r : ℕ) (hMN : M ≤ N) (hrM : r ≤ M)
    (A : Set (Fin M → ℕ)) :
    treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A ∧
        ∀ k ∈ Finset.Ico M N, r < insRank k ω} =
      treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A} *
        ENNReal.ofReal (tailProbReal M r / tailProbReal N r) := by
  let RM : Finset (Fin M → ℕ) := Fintype.piFinset fun k : Fin M => Finset.Icc 1 (k.1 + 1)
  let RN : Finset (Fin N → ℕ) := Fintype.piFinset fun k : Fin N =>
    if k.1 < M then Finset.Icc 1 (k.1 + 1) else Finset.Icc (r + 1) (k.1 + 1)
  have hins_mem : ∀ (ω : Clocks) (k : ℕ), insRank k ω ∈ Finset.Icc 1 (k + 1) := fun ω k => by
    simp only [Finset.mem_Icc]
    refine ⟨Nat.le_add_right 1 _, ?_⟩
    unfold insRank
    have hle : ((Finset.range k).filter fun j =>
        (attachment ω k).2 < (attachment ω j).2).card ≤ k :=
      (Finset.card_filter_le _ _).trans (by simp)
    omega
  -- Express both LHS and `P(A)` as finite sums over `RM` and `RN`
  classical
  let AM : Finset (Fin M → ℕ) := RM.filter fun f => f ∈ A
  have hPA : treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A} =
      ∑ f ∈ AM, ∏ k : Fin M, insProb k.1 (f k) := by
    have hunion : {ω : Clocks | (fun k : Fin M => insRank k.1 ω) ∈ A} =
        ⋃ f ∈ AM, {ω : Clocks | ∀ k : Fin M, insRank k.1 ω = f k} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, AM, Finset.mem_filter, RM, Fintype.mem_piFinset,
        exists_prop]
      constructor
      · intro hA; exact ⟨fun k => insRank k.1 ω, ⟨fun k => hins_mem ω k.1, hA⟩, fun _ => rfl⟩
      · rintro ⟨f, ⟨_, hA⟩, hf⟩
        have : (fun k : Fin M => insRank k.1 ω) = f := funext hf
        rwa [this]
    have hdisj : Set.PairwiseDisjoint (AM : Set (Fin M → ℕ))
        (fun f => {ω : Clocks | ∀ k : Fin M, insRank k.1 ω = f k}) := by
      intro f1 _ f2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; apply hne; funext k; exact (h1 k).symm.trans (h2 k)
    have hmeas : ∀ f ∈ AM, MeasurableSet {ω : Clocks | ∀ k : Fin M, insRank k.1 ω = f k} :=
      fun f _ => by
        have hEq : {ω : Clocks | ∀ k : Fin M, insRank k.1 ω = f k} =
            ⋂ k : Fin M, insRank k.1 ⁻¹' {f k} := by ext ω; simp
        rw [hEq]
        exact MeasurableSet.iInter fun k =>
          (MeasurableSet.singleton _).preimage (measurable_insRank k.1)
    rw [hunion, measure_biUnion_finset hdisj hmeas]
    simp_rw [treeMeasure_insRank_eq M]
  let AN : Finset (Fin N → ℕ) :=
    RN.filter fun g => (fun k : Fin M => g ⟨k.1, lt_of_lt_of_le k.2 hMN⟩) ∈ A
  have hLHS : treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A ∧
        ∀ k ∈ Finset.Ico M N, r < insRank k ω} =
      ∑ g ∈ AN, ∏ k : Fin N, insProb k.1 (g k) := by
    have hunion : {ω : Clocks | (fun k : Fin M => insRank k.1 ω) ∈ A ∧
          ∀ k ∈ Finset.Ico M N, r < insRank k ω} =
        ⋃ g ∈ AN, {ω : Clocks | ∀ k : Fin N, insRank k.1 ω = g k} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, AN, Finset.mem_filter, RN, Fintype.mem_piFinset,
        exists_prop]
      have h1 : ∀ k : Fin M, insRank k.1 ω = insRank (⟨k.1, lt_of_lt_of_le k.2 hMN⟩ : Fin N).1 ω :=
        fun _ => rfl
      have hA_eq : (fun k : Fin M => insRank k.1 ω) ∈ A ↔
          (fun k : Fin M => insRank (⟨k.1, lt_of_lt_of_le k.2 hMN⟩ : Fin N).1 ω) ∈ A := Iff.rfl
      constructor
      · rintro ⟨hA, hwin⟩
        refine ⟨fun k => insRank k.1 ω, ⟨fun k => ?_, hA⟩, fun _ => rfl⟩
        by_cases hk : k.1 < M
        · simp [hk, hins_mem ω k.1]
        · simp only [hk, ↓reduceIte, Finset.mem_Icc]
          have hmem := Finset.mem_Icc.mp (hins_mem ω k.1)
          have hgt := hwin k.1 (Finset.mem_Ico.mpr ⟨not_lt.mp hk, k.2⟩)
          exact ⟨hgt, hmem.2⟩
      · rintro ⟨g, ⟨hgR, hA⟩, hg⟩
        have h1 : (fun k : Fin M => insRank k.1 ω) = fun k => g ⟨k.1, lt_of_lt_of_le k.2 hMN⟩ :=
          funext fun k => hg ⟨k.1, lt_of_lt_of_le k.2 hMN⟩
        refine ⟨h1.symm ▸ hA, fun k hk => ?_⟩
        have hkN : k < N := (Finset.mem_Ico.mp hk).2
        have hkM : ¬ k < M := not_lt.mpr (Finset.mem_Ico.mp hk).1
        have hgk := hgR ⟨k, hkN⟩
        simp only [hkM, ↓reduceIte, Finset.mem_Icc] at hgk
        rw [hg ⟨k, hkN⟩]
        exact hgk.1
    have hdisj : Set.PairwiseDisjoint (AN : Set (Fin N → ℕ))
        (fun g => {ω : Clocks | ∀ k : Fin N, insRank k.1 ω = g k}) := by
      intro g1 _ g2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; apply hne; funext k; exact (h1 k).symm.trans (h2 k)
    have hmeas : ∀ g ∈ AN, MeasurableSet {ω : Clocks | ∀ k : Fin N, insRank k.1 ω = g k} :=
      fun g _ => by
        have hEq : {ω : Clocks | ∀ k : Fin N, insRank k.1 ω = g k} =
            ⋂ k : Fin N, insRank k.1 ⁻¹' {g k} := by ext ω; simp
        rw [hEq]
        exact MeasurableSet.iInter fun k =>
          (MeasurableSet.singleton _).preimage (measurable_insRank k.1)
    rw [hunion, measure_biUnion_finset hdisj hmeas]
    simp_rw [treeMeasure_insRank_eq N]
  -- Factor `∑ g ∈ AN` into `(∑ f ∈ AM) * (∏ k ∈ Ico M N, ∑ s ∈ Icc (r+1) (k+1), insProb k s)`
  let D := N - M
  let RD : Finset (Fin D → ℕ) := Fintype.piFinset fun j : Fin D => Finset.Icc (r + 1) (M + j.1 + 1)
  have hfactor : ∑ g ∈ AN, ∏ k : Fin N, insProb k.1 (g k) =
      (∑ f ∈ AM, ∏ k : Fin M, insProb k.1 (f k)) *
        (∑ h ∈ RD, ∏ j : Fin D, insProb (M + j.1) (h j)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_bij (fun (p : (Fin M → ℕ) × (Fin D → ℕ)) _ =>
        fun k : Fin N => if hk : k.1 < M then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - M, by omega⟩)
      ?_ ?_ ?_ ?_).symm
    · rintro ⟨f, h⟩ hp
      simp only [Finset.mem_product, AM, RD, Finset.mem_filter, RM, Fintype.mem_piFinset] at hp
      simp only [AN, Finset.mem_filter, RN, Fintype.mem_piFinset]
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk : k.1 < M
        · simp [hk, hp.1.1 ⟨k.1, hk⟩]
        · simp only [hk, ↓reduceIte, ↓reduceDIte]
          have := hp.2 ⟨k.1 - M, by omega⟩
          rwa [show M + (k.1 - M) = k.1 by omega] at this
      · convert hp.1.2 using 1
        funext k; simp [k.2]
    · rintro ⟨f1, h1⟩ _ ⟨f2, h2⟩ _ hEq
      ext1
      · funext k
        have := congrFun hEq ⟨k.1, lt_of_lt_of_le k.2 hMN⟩
        simpa [k.2] using this
      · funext j
        have hlt : M + j.1 < N := by omega
        have hnot : ¬ M + j.1 < M := by omega
        have := congrFun hEq ⟨M + j.1, hlt⟩
        simpa [hnot] using this
    · intro g hg
      simp only [AN, Finset.mem_filter, RN, Fintype.mem_piFinset] at hg
      refine ⟨(fun k : Fin M => g ⟨k.1, lt_of_lt_of_le k.2 hMN⟩,
          fun j : Fin D => g ⟨M + j.1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_product, AM, RD, Finset.mem_filter, RM, Fintype.mem_piFinset]
        refine ⟨⟨fun k => ?_, hg.2⟩, fun j => ?_⟩
        · have := hg.1 ⟨k.1, lt_of_lt_of_le k.2 hMN⟩
          simpa [k.2] using this
        · have hnot : ¬ M + j.1 < M := by omega
          have := hg.1 ⟨M + j.1, by omega⟩
          simpa [hnot] using this
      · funext k
        by_cases hk : k.1 < M
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
    · rintro ⟨f, h⟩ _
      -- Split `∏ k : Fin N` into `< M` and `≥ M`
      have hsplit : (∏ k : Fin N, insProb k.1 (if hk : k.1 < M then f ⟨k.1, hk⟩
            else h ⟨k.1 - M, by omega⟩)) =
          (∏ k ∈ Finset.univ.filter (fun k : Fin N => k.1 < M),
            insProb k.1 (if hk : k.1 < M then f ⟨k.1, hk⟩ else h ⟨k.1 - M, by omega⟩)) *
          (∏ k ∈ Finset.univ.filter (fun k : Fin N => ¬ k.1 < M),
            insProb k.1 (if hk : k.1 < M then f ⟨k.1, hk⟩ else h ⟨k.1 - M, by omega⟩)) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N => k.1 < M) _).symm
      rw [hsplit]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_bij (s := (Finset.univ : Finset (Fin M)))
          (t := Finset.univ.filter (fun k : Fin N => k.1 < M))
          (fun k _ => (⟨k.1, lt_of_lt_of_le k.2 hMN⟩ : Fin N)) ?_ ?_ ?_ ?_
        · intro k _; simp [k.2]
        · intro a _ b _ hEq; exact Fin.ext (Fin.mk.inj hEq)
        · intro k hk
          have hlt : k.1 < M := (Finset.mem_filter.mp hk).2
          exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro k _; simp [k.2]
      · refine Finset.prod_bij (s := (Finset.univ : Finset (Fin D)))
          (t := Finset.univ.filter (fun k : Fin N => ¬ k.1 < M))
          (fun j _ => (⟨M + j.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
        · intro j _; simp
        · intro a _ b _ hEq
          have h1 : M + a.1 = M + b.1 := Fin.mk.inj hEq
          exact Fin.ext (by omega)
        · intro k hk
          have hge : ¬ k.1 < M := (Finset.mem_filter.mp hk).2
          exact ⟨⟨k.1 - M, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro j _
          have hnot : ¬ M + j.1 < M := by omega
          simp [hnot]
  -- Evaluate `∑ h ∈ RD` = `ENNReal.ofReal (tailProbReal M r / tailProbReal N r)`
  have hRD : ∑ h ∈ RD, ∏ j : Fin D, insProb (M + j.1) (h j) =
      ENNReal.ofReal (tailProbReal M r / tailProbReal N r) := by
    rw [← Finset.prod_univ_sum (t := fun j : Fin D => Finset.Icc (r + 1) (M + j.1 + 1))
      (f := fun j s => insProb (M + j.1) s)]
    have hstep_sum : ∀ j : Fin D,
        ∑ s ∈ Finset.Icc (r + 1) (M + j.1 + 1), insProb (M + j.1) s =
          ENNReal.ofReal (tailProbReal (M + j.1) r / tailProbReal (M + j.1 + 1) r) := by
      intro j
      let K := M + j.1
      have hKr : r ≤ K := by omega
      have hsum_eq : ∑ s ∈ Finset.Icc (r + 1) (K + 1), insProb K s =
          (∑ s ∈ Finset.Icc (r + 1) (K + 1), (2 * s : ℝ≥0∞)) / ((K + 1 : ℝ≥0∞) * (K + 2)) := by
        rw [ENNReal.sum_div]
        refine Finset.sum_congr rfl fun s hs => ?_
        have h1 := (Finset.mem_Icc.mp hs).1
        have h2 := (Finset.mem_Icc.mp hs).2
        simp [insProb, show 1 ≤ s by omega, h2]
      rw [hsum_eq, tailProbReal_step K r hKr]
      have hnum_nat : ∑ s ∈ Finset.Icc (r + 1) (K + 1), (2 * s) = (K + 1 - r) * (K + 2 + r) := by
        have htri : ∀ m : ℕ, ∑ s ∈ Finset.Icc 1 m, (2 * s) = m * (m + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm => rw [Finset.sum_Icc_succ_top (by omega), ihm]; ring
        have hsplit : ∑ s ∈ Finset.Icc 1 (K + 1), (2 * s) =
            (∑ s ∈ Finset.Icc 1 r, (2 * s)) + ∑ s ∈ Finset.Icc (r + 1) (K + 1), (2 * s) := by
          have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (K + 1)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have := (Finset.mem_Icc.mp hx1).2
            have := (Finset.mem_Icc.mp hx2).1
            omega
          rw [← Finset.sum_union hdisj]
          congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have h1 := htri (K + 1)
        have h2 := htri r
        zify [hKr, show r ≤ K + 1 by omega] at h1 h2 hsplit ⊢
        linarith
      have hnum_enn : ∑ s ∈ Finset.Icc (r + 1) (K + 1), (2 * s : ℝ≥0∞) =
          (((K + 1 - r : ℕ) * (K + 2 + r) : ℕ) : ℝ≥0∞) := by
        have hcast := congrArg (fun n : ℕ => (n : ℝ≥0∞)) hnum_nat
        simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hcast
      rw [hnum_enn, ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _),
          ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        simp [Nat.cast_mul, Nat.cast_add]
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        simp [Nat.cast_add]
    simp_rw [hstep_sum]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ =>
      div_nonneg (tailProbReal_pos _ _).le (tailProbReal_pos _ _).le)]
    congr 1
    have htelesc : ∀ d : ℕ,
        ∏ j : Fin d, (tailProbReal (M + j.1) r / tailProbReal (M + j.1 + 1) r) =
          tailProbReal M r / tailProbReal (M + d) r := by
      intro d
      induction d with
      | zero => simp [div_self (tailProbReal_pos M r).ne']
      | succ d ihd =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ihd]
        have hne := (tailProbReal_pos (M + d) r).ne'
        rw [show M + (d + 1) = M + d + 1 by omega]
        field_simp [hne]
    have := htelesc D
    rwa [show M + D = N by omega] at this
  rw [hLHS, hfactor, hPA, hRD]

private lemma treeMeasure_insRank_past_and_tail (M r : ℕ) (hrM : r ≤ M)
    (A : Set (Fin M → ℕ)) :
    treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A ∧ ∀ k, M ≤ k → r < insRank k ω} =
      treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A} *
        ENNReal.ofReal (tailProbReal M r) := by
  let E : ℕ → Set Clocks := fun d =>
    {ω | (fun k : Fin M => insRank k.1 ω) ∈ A ∧ ∀ k ∈ Finset.Ico M (M + d), r < insRank k ω}
  have hinter : {ω | (fun k : Fin M => insRank k.1 ω) ∈ A ∧ ∀ k, M ≤ k → r < insRank k ω} =
      ⋂ d : ℕ, E d := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, E, Finset.mem_Ico]
    constructor
    · rintro ⟨hA, htail⟩ d; exact ⟨hA, fun k ⟨hMk, _⟩ => htail k hMk⟩
    · intro h
      refine ⟨(h 0).1, fun k hMk => (h (k - M + 1)).2 k ⟨hMk, by omega⟩⟩
  have hanti : Antitone E := by
    intro d1 d2 hd ω ⟨hA, h2⟩
    exact ⟨hA, fun k hk => h2 k (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hk).1, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (by omega)⟩)⟩
  have hmeasE : ∀ d : ℕ, NullMeasurableSet (E d) treeMeasure := fun d => by
    have hA_meas : MeasurableSet {ω : Clocks | (fun k : Fin M => insRank k.1 ω) ∈ A} := by
      have htop : MeasurableSet A := MeasurableSet.of_discrete
      exact htop.preimage (Measurable.of_eval fun k : Fin M => measurable_insRank k.1)
    have hwin_meas : MeasurableSet {ω : Clocks | ∀ k ∈ Finset.Ico M (M + d), r < insRank k ω} := by
      have hEq : {ω : Clocks | ∀ k ∈ Finset.Ico M (M + d), r < insRank k ω} =
          ⋂ k ∈ Finset.Ico M (M + d), insRank k ⁻¹' Ioi r := by ext ω; simp
      rw [hEq]
      exact Finset.measurableSet_biInter _ fun k _ =>
        (MeasurableSet.of_discrete : MeasurableSet (Ioi r)).preimage (measurable_insRank k)
    exact (hA_meas.inter hwin_meas).nullMeasurableSet
  have htend_lhs : Tendsto (fun d : ℕ => treeMeasure (E d)) atTop
      (𝓝 (treeMeasure (⋂ d : ℕ, E d))) :=
    MeasureTheory.tendsto_measure_iInter_atTop hmeasE hanti ⟨0, measure_ne_top _ _⟩
  have hval : ∀ d : ℕ, treeMeasure (E d) =
      treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A} *
        ENNReal.ofReal (tailProbReal M r / tailProbReal (M + d) r) :=
    fun d => treeMeasure_insRank_past_and_window M (M + d) r (Nat.le_add_right M d) hrM A
  have htend_rhs : Tendsto (fun d : ℕ =>
        treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A} *
          ENNReal.ofReal (tailProbReal M r / tailProbReal (M + d) r)) atTop
      (𝓝 (treeMeasure {ω | (fun k : Fin M => insRank k.1 ω) ∈ A} *
        ENNReal.ofReal (tailProbReal M r))) := by
    have hdiv : Tendsto (fun d : ℕ => tailProbReal M r / tailProbReal (M + d) r) atTop
        (𝓝 (tailProbReal M r)) := by
      have h1 := (tendsto_const_nhds (x := tailProbReal M r)).div (tendsto_tailProbReal M r)
        one_ne_zero
      rw [div_one] at h1
      exact h1
    have hofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
    exact ENNReal.Tendsto.const_mul hofReal (Or.inr (measure_ne_top _ _))
  rw [hinter]
  exact tendsto_nhds_unique htend_lhs (htend_rhs.congr fun d => (hval d).symm)

/-! #### Explicit transition kernel and algebraic identities for `record_chain_law` -/

private lemma rankTail_eq_tailProbReal_div {r a x : ℕ} (hr : 1 ≤ r) (hra : r < a)
    (hx1 : 1 ≤ x) (hxa : x ≤ a - r) :
    rankTail r a x = tailProbReal (a - 1) (r + x - 1) / tailProbReal (a - 1) r := by
  have hx0 : x ≠ 0 := by omega
  have hnot : ¬ a - r < x := by omega
  simp only [rankTail, hx0, hnot, ↓reduceIte]
  unfold tailProbReal
  have ha1 : a - 1 + 1 = a := by omega
  have h1 : 2 * a - 1 = (a - r - x) + (a + r + x - 1) := by omega
  have h2 : 2 * a - 1 = (a - r - 1) + (a + r) := by omega
  have hc1 : (((2 * a - 1).choose (a - r - x) : ℕ) : ℝ) *
      (((a - r - x).factorial : ℝ) * ((a + r + x - 1).factorial : ℝ)) =
      ((2 * a - 1).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show a - r - x ≤ 2 * a - 1 by omega)
    rw [show 2 * a - 1 - (a - r - x) = a + r + x - 1 by omega] at this
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) this
    simpa [Nat.cast_mul, mul_assoc] using hcast
  have hc2 : (((2 * a - 1).choose (a - r - 1) : ℕ) : ℝ) *
      (((a - r - 1).factorial : ℝ) * ((a + r).factorial : ℝ)) =
      ((2 * a - 1).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show a - r - 1 ≤ 2 * a - 1 by omega)
    rw [show 2 * a - 1 - (a - r - 1) = a + r by omega] at this
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) this
    simpa [Nat.cast_mul, mul_assoc] using hcast
  have hsub1 : a - 1 - (r + x - 1) = a - r - x := by omega
  have hadd1 : a - 1 + 1 + (r + x - 1) = a + r + x - 1 := by omega
  have hsub2 : a - 1 - r = a - r - 1 := by omega
  have hadd2 : a - 1 + 1 + r = a + r := by omega
  rw [hsub1, hadd1, hsub2, hadd2]
  have hf_ne : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch2_ne : (((2 * a - 1).choose (a - r - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [div_eq_div_iff hch2_ne (div_ne_zero (mul_ne_zero (hf_ne _) (hf_ne _))
    (mul_ne_zero (hf_ne _) (hf_ne _)))]
  field_simp [hf_ne]
  have hEq : (((2 * a - 1).choose (a - r - x) : ℕ) : ℝ) *
        (((a - r - x).factorial : ℝ) * ((a + r + x - 1).factorial : ℝ)) =
      (((2 * a - 1).choose (a - r - 1) : ℕ) : ℝ) *
        (((a - r - 1).factorial : ℝ) * ((a + r).factorial : ℝ)) :=
    hc1.trans hc2.symm
  nlinarith

private lemma rankTail_nonneg (r a x : ℕ) : 0 ≤ rankTail r a x := by
  unfold rankTail
  split_ifs <;> positivity

private lemma rankTail_one {r a : ℕ} (hra : r < a) : rankTail r a 1 = 1 := by
  have hnot : ¬ a - r < 1 := by omega
  simp only [rankTail, one_ne_zero, hnot, ↓reduceIte]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

private lemma rankTail_sub_succ {r a r' : ℕ} (hr : 1 ≤ r) (hrr' : r < r') (hr'a : r' ≤ a) :
    rankTail r a (r' - r) - rankTail r a (r' - r + 1) =
      rankTail r a (r' - r) * (2 * (r' : ℝ) / ((a : ℝ) + r')) := by
  have h1 : 1 ≤ r' - r := by omega
  have h2 : r' - r ≤ a - r := by omega
  by_cases hlast : r' = a
  · rw [hlast]
    have hgt : a - r < a - r + 1 := by omega
    have hzero : rankTail r a (a - r + 1) = 0 := by
      simp [rankTail, hgt]
    rw [hzero, sub_zero]
    have ha_pos : (a : ℝ) ≠ 0 := by
      have : 0 < a := by omega
      positivity
    field_simp [ha_pos]; ring
  · have h3 : r' - r + 1 ≤ a - r := by omega
    rw [rankTail_eq_tailProbReal_div hr (by omega) h1 h2,
      rankTail_eq_tailProbReal_div hr (by omega) (by omega) h3]
    have hsub : r + (r' - r) - 1 = r' - 1 := by omega
    have hsub2 : r + (r' - r + 1) - 1 = r' := by omega
    rw [hsub, hsub2]
    have hratio : tailProbReal (a - 1) r' =
        tailProbReal (a - 1) (r' - 1) * (((a - r' : ℕ) : ℝ) / ((a : ℝ) + r')) := by
      unfold tailProbReal
      have h1' : a - 1 - (r' - 1) = (a - 1 - r') + 1 := by omega
      have h2' : a - 1 + 1 + r' = (a - 1 + 1 + (r' - 1)) + 1 := by omega
      have h3' : (a - 1 - r') + 1 = a - r' := by omega
      have h4' : a - 1 + 1 + (r' - 1) + 1 = a + r' := by omega
      have hf1 : ((a - 1 - (r' - 1)).factorial : ℝ) =
          ((a - r' : ℕ) : ℝ) * ((a - 1 - r').factorial : ℝ) := by
        rw [h1', Nat.factorial_succ, h3']; push_cast; rfl
      have hf2 : ((a - 1 + 1 + r').factorial : ℝ) =
          ((a : ℝ) + r') * ((a - 1 + 1 + (r' - 1)).factorial : ℝ) := by
        rw [h2', Nat.factorial_succ, h4']; push_cast; ring
      rw [hf1, hf2]
      have hf_ne : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n =>
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hne1 : ((a - r' : ℕ) : ℝ) ≠ 0 := by
        have : 0 < a - r' := by omega
        positivity
      have hne2 : (a : ℝ) + r' ≠ 0 := by
        have : 0 < a := by omega
        positivity
      field_simp [hf_ne, hne1, hne2]
    rw [hratio]
    have hden : (a : ℝ) + r' ≠ 0 := by
      have : 0 < a := by omega
      positivity
    have hcast : ((a - r' : ℕ) : ℝ) = (a : ℝ) - r' := Nat.cast_sub hr'a
    rw [hcast]
    field_simp [hden]
    ring

private noncomputable def recordStepPMF (r a r' a' : ℕ) : ℝ≥0∞ :=
  if r < r' ∧ r' ≤ a ∧ a < a' then
    ENNReal.ofReal (rankTail r a (r' - r) *
      (2 * (r' : ℝ) / (((a' : ℝ) + r' - 1) * ((a' : ℝ) + r'))))
  else 0

private lemma tsum_inv_consecutive (c : ℕ) (hc : 1 ≤ c) :
    ∑' k : ℕ, ENNReal.ofReal (1 / (((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ))) =
      ENNReal.ofReal (1 / (c : ℝ)) := by
  have hsum : HasSum (fun k : ℕ => 1 / (((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ)))
      (1 / (c : ℝ)) := by
    have hpart : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 / (((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ))) =
          1 / (c : ℝ) - 1 / ((c + N : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have h1 : (c : ℝ) ≠ 0 := by positivity
        have h2 : (c + N : ℝ) ≠ 0 := by positivity
        have h3 : (c + N + 1 : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2, h3]
        ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
    simp_rw [hpart]
    have ht0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((c + N : ℕ) : ℝ)) atTop (𝓝 0) := by
      have := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
        (Filter.tendsto_atTop_add_const_left atTop (c : ℝ) tendsto_natCast_atTop_atTop)
      refine this.congr fun N => by push_cast; rfl
    simpa using tendsto_const_nhds.sub ht0
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]

private lemma tsum_recordStepPMF_ge {r a r' y : ℕ} (hrr' : r < r') (hr'a : r' ≤ a) (hy : 1 ≤ y) :
    ∑' a' : ℕ, (if a + y ≤ a' then recordStepPMF r a r' a' else 0) =
      ENNReal.ofReal (rankTail r a (r' - r) * (2 * (r' : ℝ) / ((a : ℝ) + r' + y - 1))) := by
  have hshift : (∑' a' : ℕ, if a + y ≤ a' then recordStepPMF r a r' a' else 0) =
      ∑' k : ℕ, recordStepPMF r a r' (a + y + k) := by
    rw [← tsum_subtype_eq_of_support_subset (s := Ici (a + y)) (by
      intro x hx; simp only [Function.mem_support, ne_eq] at hx
      by_contra hnot; exact hx (ite_eq_right_iff.mpr fun h => absurd h hnot))]
    let e : ℕ ≃ Ici (a + y) :=
      { toFun := fun k => ⟨a + y + k, Nat.le_add_right _ _⟩
        invFun := fun x => x.1 - (a + y)
        left_inv := fun k => Nat.add_sub_cancel_left (a + y) k
        right_inv := fun x => Subtype.ext (Nat.add_sub_cancel' (show a + y ≤ x.1 from x.2)) }
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun k => ?_
    simp [e]
  rw [hshift]
  have hterm : ∀ k : ℕ, recordStepPMF r a r' (a + y + k) =
      ENNReal.ofReal (rankTail r a (r' - r) * (2 * (r' : ℝ))) *
        ENNReal.ofReal (1 / ((((a + y + r' - 1) + k : ℕ) : ℝ) *
          (((a + y + r' - 1) + k + 1 : ℕ) : ℝ))) := fun k => by
    unfold recordStepPMF
    have hlt : a < a + y + k := by omega
    simp only [hrr', hr'a, hlt, and_self, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (mul_nonneg (rankTail_nonneg _ _ _) (by positivity))]
    congr 1
    have hc1 : ((((a + y + r' - 1) + k : ℕ) : ℝ)) = ((a + y + k : ℕ) : ℝ) + r' - 1 := by
      have : 1 ≤ a + y + r' := by omega
      have hsub : ((a + y + r' - 1 : ℕ) : ℝ) = (a + y + r' : ℝ) - 1 := by
        rw [Nat.cast_sub this]; push_cast; ring
      push_cast; linarith
    have hc2 : ((((a + y + r' - 1) + k + 1 : ℕ) : ℝ)) = ((a + y + k : ℕ) : ℝ) + r' := by
      have : (a + y + r' - 1) + k + 1 = a + y + k + r' := by omega
      rw [this]; push_cast; ring
    rw [hc1, hc2]; ring
  simp_rw [hterm, ENNReal.tsum_mul_left, tsum_inv_consecutive (a + y + r' - 1) (by omega)]
  rw [← ENNReal.ofReal_mul (mul_nonneg (rankTail_nonneg _ _ _) (by positivity))]
  congr 1
  have hc : ((a + y + r' - 1 : ℕ) : ℝ) = (a : ℝ) + r' + y - 1 := by
    have : 1 ≤ a + y + r' := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [hc]; ring

private noncomputable def recordKernel : Kernel (ℕ × ℕ) (ℕ × ℕ) :=
  Kernel.ofFunOfCountable fun z =>
    if 1 ≤ z.1 ∧ z.1 < z.2 then
      Measure.sum fun w : ℕ × ℕ => recordStepPMF z.1 z.2 w.1 w.2 • Measure.dirac w
    else Measure.dirac z

private lemma recordKernel_apply_singleton {r a r' a' : ℕ} (hr : 1 ≤ r) (hra : r < a) :
    recordKernel (r, a) {(r', a')} = recordStepPMF r a r' a' := by
  change (if 1 ≤ r ∧ r < a then
      Measure.sum fun w : ℕ × ℕ => recordStepPMF r a w.1 w.2 • Measure.dirac w
    else Measure.dirac (r, a)) {(r', a')} = recordStepPMF r a r' a'
  simp only [hr, hra, and_self, ↓reduceIte, Measure.sum_apply _ (MeasurableSet.singleton _),
    smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  rw [tsum_eq_single (r', a') (fun w hw => by simp [hw])]
  simp

private lemma recordKernel_apply_set {r a : ℕ} (hr : 1 ≤ r) (hra : r < a) (S : Set (ℕ × ℕ)) :
    recordKernel (r, a) S = ∑' w : ℕ × ℕ, S.indicator (fun w => recordStepPMF r a w.1 w.2) w := by
  change (if 1 ≤ r ∧ r < a then
      Measure.sum fun w : ℕ × ℕ => recordStepPMF r a w.1 w.2 • Measure.dirac w
    else Measure.dirac (r, a)) S = _
  simp only [hr, hra, and_self, ↓reduceIte,
    Measure.sum_apply _ (MeasurableSet.of_discrete : MeasurableSet S),
    smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete : MeasurableSet S)]
  refine tsum_congr fun w => ?_
  by_cases hw : w ∈ S <;> simp [hw]

private lemma recordKernel_fst_eq {r a r' : ℕ} (hr : 1 ≤ r) (hra : r < a)
    (hrr' : r < r') (hr'a : r' ≤ a) :
    recordKernel (r, a) {z | z.1 = r'} =
      ENNReal.ofReal (rankTail r a (r' - r) - rankTail r a (r' - r + 1)) := by
  rw [recordKernel_apply_set hr hra, tsum_prod']
  rw [tsum_eq_single r' (fun u hu => by
    refine tsum_eq_zero_iff.mpr fun v => ?_
    simp [Set.indicator, hu])]
  have h1 : (∑' v : ℕ, ({z : ℕ × ℕ | z.1 = r'}).indicator
        (fun w => recordStepPMF r a w.1 w.2) (r', v)) =
      ∑' v : ℕ, if a + 1 ≤ v then recordStepPMF r a r' v else 0 := by
    refine tsum_congr fun v => ?_
    by_cases hv : a + 1 ≤ v
    · simp [hv]
    · have hnot : ¬ a < v := by omega
      simp [hv, recordStepPMF, hnot]
  rw [h1, tsum_recordStepPMF_ge hrr' hr'a le_rfl]
  simp only [Nat.cast_one, add_sub_cancel_right]
  rw [rankTail_sub_succ hr hrr' hr'a]

private lemma recordKernel_tail_ge {r a x : ℕ} (hr : 1 ≤ r) (hra : r < a) :
    recordKernel (r, a) {z | r + x ≤ z.1} = ENNReal.ofReal (rankTail r a x) := by
  rw [recordKernel_apply_set hr hra, tsum_prod']
  have hzero_out : ∀ u : ℕ, u ∉ Finset.Icc (max (r + 1) (r + x)) a →
      (∑' v : ℕ, ({z : ℕ × ℕ | r + x ≤ z.1}).indicator
        (fun w => recordStepPMF r a w.1 w.2) (u, v)) = 0 := by
    intro u hu
    refine tsum_eq_zero_iff.mpr fun v => ?_
    by_cases hmem : r + x ≤ u
    · simp only [Set.indicator, mem_ofPred_eq, hmem, ↓reduceIte, recordStepPMF]
      have hnot : ¬ (r < u ∧ u ≤ a) := by
        intro ⟨h1, h2⟩
        exact hu (Finset.mem_Icc.mpr ⟨max_le (by omega) hmem, h2⟩)
      split_ifs with hc
      · exact absurd ⟨hc.1, hc.2.1⟩ hnot
      · rfl
    · simp [Set.indicator, hmem]
  rw [tsum_eq_sum (s := Finset.Icc (max (r + 1) (r + x)) a) hzero_out]
  have hterm : ∀ u ∈ Finset.Icc (max (r + 1) (r + x)) a,
      (∑' v : ℕ, ({z : ℕ × ℕ | r + x ≤ z.1}).indicator
        (fun w => recordStepPMF r a w.1 w.2) (u, v)) =
        ENNReal.ofReal (rankTail r a (u - r) - rankTail r a (u - r + 1)) := by
    intro u hu
    have h1 := (Finset.mem_Icc.mp hu).1
    have h2 := (Finset.mem_Icc.mp hu).2
    have hrx : r + x ≤ u := le_trans (le_max_right _ _) h1
    have hru : r < u := lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans (le_max_left _ _) h1)
    have hEq := recordKernel_fst_eq hr hra hru h2
    rw [recordKernel_apply_set hr hra, tsum_prod',
      tsum_eq_single u (fun w hw => tsum_eq_zero_iff.mpr fun v => by simp [Set.indicator, hw])]
      at hEq
    rw [← hEq]
    refine tsum_congr fun v => by simp [Set.indicator, hrx]
  rw [Finset.sum_congr rfl hterm]
  by_cases hxa : a - r < x
  · have hempty : Finset.Icc (max (r + 1) (r + x)) a = ∅ := by
      ext u; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hx0 : x ≠ 0 := by omega
    rw [hempty, Finset.sum_empty]
    simp [rankTail, hx0, hxa]
  · have hxle : x ≤ a - r := not_lt.mp hxa
    have hnn : ∀ u ∈ Finset.Icc (max (r + 1) (r + x)) a,
        0 ≤ rankTail r a (u - r) - rankTail r a (u - r + 1) := fun u hu => by
      have h1 := (Finset.mem_Icc.mp hu).1
      have h2 := (Finset.mem_Icc.mp hu).2
      have hru : r < u := lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans (le_max_left _ _) h1)
      rw [rankTail_sub_succ hr hru h2]
      exact mul_nonneg (rankTail_nonneg _ _ _) (by positivity)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    congr 1
    let x0 := max 1 x
    have hx0_eq : max (r + 1) (r + x) = r + x0 := by dsimp [x0]; omega
    rw [hx0_eq]
    have htel : ∀ d : ℕ,
        ∑ u ∈ Finset.Icc (r + x0) (r + x0 + d),
          (rankTail r a (u - r) - rankTail r a (u - r + 1)) =
          rankTail r a x0 - rankTail r a (x0 + d + 1) := by
      intro d
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [show r + x0 + (d + 1) = (r + x0 + d) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega), ihd]
        have hsub : r + x0 + d + 1 - r = x0 + d + 1 := by omega
        rw [hsub]
        have hsub2 : x0 + (d + 1) + 1 = x0 + d + 1 + 1 := by omega
        rw [hsub2]; ring
    have hIcc_eq : Finset.Icc (r + x0) a = Finset.Icc (r + x0) (r + x0 + (a - (r + x0))) := by
      congr 1; dsimp [x0]; omega
    rw [hIcc_eq, htel (a - (r + x0))]
    have hlast_gt : a - r < x0 + (a - (r + x0)) + 1 := by dsimp [x0]; omega
    have hlast_zero : rankTail r a (x0 + (a - (r + x0)) + 1) = 0 := by
      simp [rankTail, hlast_gt]
    rw [hlast_zero, sub_zero]
    by_cases hx0' : x = 0
    · subst hx0'
      simp only [x0, max_eq_left zero_le_one, rankTail_one hra]
      simp [rankTail]
    · have : x0 = x := max_eq_right (by omega)
      rw [this]

private instance : IsMarkovKernel recordKernel := by
  constructor
  intro z
  by_cases hz : 1 ≤ z.1 ∧ z.1 < z.2
  · constructor
    have h1 := recordKernel_tail_ge hz.1 hz.2 (x := 0)
    have hzero : recordKernel z {w | w.1 < z.1} = 0 := by
      rw [show z = (z.1, z.2) from rfl, recordKernel_apply_set hz.1 hz.2]
      refine tsum_eq_zero_iff.mpr fun w => ?_
      by_cases hw : w.1 < z.1
      · simp only [Set.indicator, mem_ofPred_eq, hw, ↓reduceIte, recordStepPMF]
        have hnot : ¬ z.1 < w.1 := by omega
        simp [hnot]
      · simp [Set.indicator, hw]
    have hadd : recordKernel z Set.univ =
        recordKernel z {w | z.1 + 0 ≤ w.1} + recordKernel z {w | w.1 < z.1} := by
      rw [← measure_union (Set.disjoint_left.mpr fun w h1 h2 => by
          simp only [mem_ofPred_eq] at h1 h2; omega)
        (MeasurableSet.of_discrete : MeasurableSet _)]
      congr 1; ext w; simp; omega
    have h1' : recordKernel z {w | z.1 + 0 ≤ w.1} = ENNReal.ofReal (rankTail z.1 z.2 0) := h1
    rw [hadd, hzero, add_zero, h1']
    simp [rankTail]
  · change IsProbabilityMeasure (if 1 ≤ z.1 ∧ z.1 < z.2 then _ else Measure.dirac z)
    simp only [hz, ↓reduceIte]; infer_instance

/-! #### Cylinder-probability equality for `record` and `markovChainMeasure recordKernel` -/

private def ValidRecordPrefix : ∀ n, (Fin (n + 1) → ℕ × ℕ) → Prop
  | 0, z => (z 0).1 = 1 ∧ 2 ≤ (z 0).2
  | n + 1, z =>
      ValidRecordPrefix n (fun i => z i.castSucc) ∧
      (z (Fin.last n).castSucc).1 < (z (Fin.last (n + 1))).1 ∧
      (z (Fin.last (n + 1))).1 ≤ (z (Fin.last n).castSucc).2 ∧
      (z (Fin.last n).castSucc).2 < (z (Fin.last (n + 1))).2

private lemma validRecordPrefix_of_regular {ω : Clocks}
    (hinj : Function.Injective fun n => (attachment ω n).2)
    (hmax : ∀ k : ℕ, ∃ m, k ≤ m ∧ ∀ j, k ≤ j → (attachment ω j).2 ≤ (attachment ω m).2)
    (n : ℕ) : ValidRecordPrefix n (fun i : Fin (n + 1) => record i.1 ω) := by
  have hord := record_regular_order hinj hmax
  induction n with
  | zero =>
    refine ⟨hord.1, ?_⟩
    have h1 := hord.1
    have h2 := (hord.2 0).1
    change 2 ≤ (record 0 ω).2
    change (record 0 ω).1 = 1 at h1
    change (record 0 ω).1 < (record 0 ω).2 at h2
    omega
  | succ n ih =>
    refine ⟨ih, (hord.2 n).2.1, (hord.2 n).2.2.1, (hord.2 n).2.2.2⟩

private lemma validRecordPrefix_bounds {n : ℕ} {z : Fin (n + 1) → ℕ × ℕ}
    (hv : ValidRecordPrefix n z) :
    1 ≤ (z (Fin.last n)).1 ∧ (z (Fin.last n)).1 < (z (Fin.last n)).2 := by
  induction n with
  | zero =>
    have h0 : (z 0).1 = 1 := hv.1
    have h1 : 2 ≤ (z 0).2 := hv.2
    change 1 ≤ (z 0).1 ∧ (z 0).1 < (z 0).2
    omega
  | succ n ih =>
    have hprev := ih hv.1
    have h1 := hv.2.1; have h2 := hv.2.2.1; have h3 := hv.2.2.2
    omega

/-- Past condition on `(insRank 0, ..., insRank (a_n - 2))` characterizing the first `n + 1`
records when combined with the tail condition `∀ k ≥ a_n - 1, r_n < insRank k`. -/
private def PastRecordCond : ∀ n, (Fin (n + 1) → ℕ × ℕ) → (ℕ → ℕ) → Prop
  | 0, z, I => I ((z 0).2 - 2) = 1
  | n + 1, z, I =>
      PastRecordCond n (fun i => z i.castSucc) I ∧
      (∀ j, (z (Fin.last n).castSucc).2 - 1 ≤ j → j < (z (Fin.last (n + 1))).2 - 2 →
        (z (Fin.last (n + 1))).1 ≤ I j) ∧
      I ((z (Fin.last (n + 1))).2 - 2) = (z (Fin.last (n + 1))).1

private lemma pastRecordCond_depends_lt {n : ℕ} {z : Fin (n + 1) → ℕ × ℕ}
    (hv : ValidRecordPrefix n z) {I₁ I₂ : ℕ → ℕ}
    (heq : ∀ k < (z (Fin.last n)).2 - 1, I₁ k = I₂ k) :
    PastRecordCond n z I₁ ↔ PastRecordCond n z I₂ := by
  induction n with
  | zero =>
    have h2 : 2 ≤ (z 0).2 := hv.2
    have hlt : (z 0).2 - 2 < (z 0).2 - 1 := by omega
    simp only [PastRecordCond, heq _ hlt]
  | succ n ih =>
    have hlt_prev : (z (Fin.last n).castSucc).2 < (z (Fin.last (n + 1))).2 := hv.2.2.2
    have hprev_b := validRecordPrefix_bounds hv.1
    have hih := ih hv.1 (fun k hk => heq k (by omega))
    simp only [PastRecordCond]
    have hlast : I₁ ((z (Fin.last (n + 1))).2 - 2) = I₂ ((z (Fin.last (n + 1))).2 - 2) :=
      heq _ (by omega)
    constructor
    · rintro ⟨hp, hmid, hl⟩
      refine ⟨hih.mp hp, fun j hj1 hj2 => ?_, hlast ▸ hl⟩
      rw [← heq j (by omega)]; exact hmid j hj1 hj2
    · rintro ⟨hp, hmid, hl⟩
      refine ⟨hih.mpr hp, fun j hj1 hj2 => ?_, hlast.symm ▸ hl⟩
      rw [heq j (by omega)]; exact hmid j hj1 hj2

private lemma record_prefix_iff_past_and_tail {ω : Clocks}
    (hinj : Function.Injective fun n => (attachment ω n).2)
    (hmax : ∀ k : ℕ, ∃ m, k ≤ m ∧ ∀ j, k ≤ j → (attachment ω j).2 ≤ (attachment ω m).2)
    {n : ℕ} {z : Fin (n + 1) → ℕ × ℕ} (hv : ValidRecordPrefix n z) :
    (∀ i : Fin (n + 1), record i.1 ω = z i) ↔
      PastRecordCond n z (fun k => insRank k ω) ∧
        ∀ k, (z (Fin.last n)).2 - 1 ≤ k → (z (Fin.last n)).1 < insRank k ω := by
  let L : ℕ → ℝ := fun k => (attachment ω k).2
  induction n with
  | zero =>
    have hr0 : (z 0).1 = 1 := hv.1
    have ha0 : 2 ≤ (z 0).2 := hv.2
    constructor
    · intro h
      have h0 : record 0 ω = z 0 := h 0
      have hp0 : peakIndex L 0 = (z 0).2 - 2 := by
        have := congrArg Prod.snd h0
        change peakIndex L 0 + 2 = (z 0).2 at this
        omega
      have hr_eq : insRank ((z 0).2 - 2) ω = 1 := by
        have := congrArg Prod.fst h0
        rw [record, recordOf, hp0] at this
        exact this.trans hr0
      refine ⟨hr_eq, fun k hk => ?_⟩
      have hmax0 : ∀ j, 0 ≤ j → j ≠ peakIndex L 0 → L j < L (peakIndex L 0) := by
        obtain ⟨m, hm0, hm⟩ := hmax 0
        have hsp := suffixPeak_spec hm0 hm
        exact fun j hj hne => lt_of_le_of_ne (hsp.2 j hj) (fun hEq => hne (hinj hEq))
      have hgt := ((suffixPeak_iff_insRank hinj (Nat.zero_le _)).1 hmax0).2 k
        (by change (z 0).2 - 1 ≤ k at hk; omega)
      rw [hp0, ← insRank_eq_insRankOf, hr_eq] at hgt
      change (z 0).1 < insRank k ω
      rwa [hr0]
    · rintro ⟨hI, htail⟩
      have hI' : insRank ((z 0).2 - 2) ω = 1 := hI
      have hbefore : ∀ j, 0 ≤ j → j < (z 0).2 - 2 → insRankOf L ((z 0).2 - 2) ≤ insRankOf L j := by
        intro j _ _
        change insRank ((z 0).2 - 2) ω ≤ insRank j ω
        rw [hI']
        exact Nat.le_add_right 1 _
      have hafter : ∀ j, (z 0).2 - 2 < j → insRankOf L ((z 0).2 - 2) < insRankOf L j := by
        intro j hj
        change insRank ((z 0).2 - 2) ω < insRank j ω
        rw [hI']
        have := htail j (by change (z 0).2 - 1 ≤ j; omega)
        change (z 0).1 < insRank j ω at this
        rwa [hr0] at this
      have hmax0 := (suffixPeak_iff_insRank hinj (Nat.zero_le _)).2 ⟨hbefore, hafter⟩
      have hp0 : peakIndex L 0 = (z 0).2 - 2 :=
        suffixPeak_eq_of_unique (Nat.zero_le _) hmax0
      intro i
      rw [Fin.eq_zero i]
      apply Prod.ext
      · change insRank (peakIndex L 0) ω = (z 0).1
        rw [hp0, hI', hr0]
      · change peakIndex L 0 + 2 = (z 0).2
        rw [hp0]; omega
  | succ n ih =>
    let z' : Fin (n + 1) → ℕ × ℕ := fun i => z i.castSucc
    have hv' : ValidRecordPrefix n z' := hv.1
    have hrr : (z (Fin.last n).castSucc).1 < (z (Fin.last (n + 1))).1 := hv.2.1
    have hra : (z (Fin.last (n + 1))).1 ≤ (z (Fin.last n).castSucc).2 := hv.2.2.1
    have haa : (z (Fin.last n).castSucc).2 < (z (Fin.last (n + 1))).2 := hv.2.2.2
    have hprev_b := validRecordPrefix_bounds hv'
    constructor
    · intro h
      have hprev : ∀ i : Fin (n + 1), record i.1 ω = z' i := fun i => h i.castSucc
      have ⟨hpast, _⟩ := (ih hv').1 hprev
      have hlast : record (n + 1) ω = z (Fin.last (n + 1)) := h (Fin.last (n + 1))
      have hp_prev : peakIndex L n = (z (Fin.last n).castSucc).2 - 2 := by
        have := congrArg Prod.snd (h (Fin.last n).castSucc)
        change peakIndex L n + 2 = (z (Fin.last n).castSucc).2 at this
        omega
      have hp_next : peakIndex L (n + 1) = (z (Fin.last (n + 1))).2 - 2 := by
        have := congrArg Prod.snd hlast
        change peakIndex L (n + 1) + 2 = (z (Fin.last (n + 1))).2 at this
        omega
      have hr_next : insRank ((z (Fin.last (n + 1))).2 - 2) ω = (z (Fin.last (n + 1))).1 := by
        have := congrArg Prod.fst hlast
        rw [record, recordOf, hp_next] at this
        exact this
      have hmax_next : ∀ j, peakIndex L n + 1 ≤ j → j ≠ peakIndex L (n + 1) →
          L j < L (peakIndex L (n + 1)) := by
        obtain ⟨m, hm1, hm⟩ := hmax (peakIndex L n + 1)
        have hsp := suffixPeak_spec hm1 hm
        exact fun j hj hne => lt_of_le_of_ne (hsp.2 j hj) (fun hEq => hne (hinj hEq))
      have hkm : peakIndex L n + 1 ≤ peakIndex L (n + 1) := by
        have h1 := hprev_b.1; have h2 := hprev_b.2
        change 1 ≤ (z (Fin.last n).castSucc).1 at h1
        change (z (Fin.last n).castSucc).1 < (z (Fin.last n).castSucc).2 at h2
        omega
      have ⟨hb, ha⟩ := (suffixPeak_iff_insRank hinj hkm).1 hmax_next
      refine ⟨⟨hpast, fun j hj1 hj2 => ?_, hr_next⟩, fun k hk => ?_⟩
      · have h1 := hprev_b.1; have h2 := hprev_b.2
        change 1 ≤ (z (Fin.last n).castSucc).1 at h1
        change (z (Fin.last n).castSucc).1 < (z (Fin.last n).castSucc).2 at h2
        have := hb j (by omega) (by omega)
        rwa [hp_next, ← insRank_eq_insRankOf, hr_next] at this
      · have h1 := hprev_b.1; have h2 := hprev_b.2
        change 1 ≤ (z (Fin.last n).castSucc).1 at h1
        change (z (Fin.last n).castSucc).1 < (z (Fin.last n).castSucc).2 at h2
        have := ha k (by omega)
        rwa [hp_next, ← insRank_eq_insRankOf, hr_next] at this
    · rintro ⟨⟨hpast, hmid, hr_next⟩, htail⟩
      dsimp only [PastRecordCond] at hpast hmid hr_next
      have h1 := hprev_b.1; have h2 := hprev_b.2
      change 1 ≤ (z (Fin.last n).castSucc).1 at h1
      change (z (Fin.last n).castSucc).1 < (z (Fin.last n).castSucc).2 at h2
      have htail_prev : ∀ k, (z' (Fin.last n)).2 - 1 ≤ k → (z' (Fin.last n)).1 < insRank k ω := by
        intro k hk
        by_cases hlt : k < (z (Fin.last (n + 1))).2 - 2
        · exact lt_of_lt_of_le hrr (hmid k hk hlt)
        · by_cases heq : k = (z (Fin.last (n + 1))).2 - 2
          · rw [heq]; change (z (Fin.last n).castSucc).1 < insRank ((z (Fin.last (n + 1))).2 - 2) ω
            rw [hr_next]; exact hrr
          · exact lt_trans hrr (htail k (by omega))
      have hprev : ∀ i : Fin (n + 1), record i.1 ω = z' i := (ih hv').2 ⟨hpast, htail_prev⟩
      have hp_prev : peakIndex L n = (z (Fin.last n).castSucc).2 - 2 := by
        have := congrArg Prod.snd (hprev (Fin.last n))
        change peakIndex L n + 2 = (z (Fin.last n).castSucc).2 at this
        omega
      have hkm : peakIndex L n + 1 ≤ (z (Fin.last (n + 1))).2 - 2 := by omega
      have hmax_next : ∀ j, peakIndex L n + 1 ≤ j → j ≠ (z (Fin.last (n + 1))).2 - 2 →
          L j < L ((z (Fin.last (n + 1))).2 - 2) := by
        refine (suffixPeak_iff_insRank hinj hkm).2 ⟨fun j hj1 hj2 => ?_, fun j hj => ?_⟩
        · change insRank ((z (Fin.last (n + 1))).2 - 2) ω ≤ insRank j ω
          rw [hr_next]; exact hmid j (by omega) hj2
        · change insRank ((z (Fin.last (n + 1))).2 - 2) ω < insRank j ω
          rw [hr_next]; exact htail j (by omega)
      have hp_next : peakIndex L (n + 1) = (z (Fin.last (n + 1))).2 - 2 :=
        suffixPeak_eq_of_unique hkm hmax_next
      intro i
      refine Fin.lastCases ?_ (fun j => hprev j) i
      apply Prod.ext
      · change insRank (peakIndex L (n + 1)) ω = (z (Fin.last (n + 1))).1
        rw [hp_next]; exact hr_next
      · change peakIndex L (n + 1) + 2 = (z (Fin.last (n + 1))).2
        rw [hp_next]; omega

private lemma treeMeasure_record_prefix_step {n : ℕ} (z : Fin (n + 2) → ℕ × ℕ) :
    treeMeasure {ω | ∀ i : Fin (n + 2), record i.1 ω = z i} =
      treeMeasure {ω | ∀ i : Fin (n + 1), record i.1 ω = z i.castSucc} *
        recordKernel (z (Fin.last n).castSucc) {z (Fin.last (n + 1))} := by
  by_cases hv : ValidRecordPrefix (n + 1) z
  · let z' : Fin (n + 1) → ℕ × ℕ := fun i => z i.castSucc
    let r := (z (Fin.last n).castSucc).1
    let a := (z (Fin.last n).castSucc).2
    let r' := (z (Fin.last (n + 1))).1
    let a' := (z (Fin.last (n + 1))).2
    have hprev_b : 1 ≤ r ∧ r < a := validRecordPrefix_bounds hv.1
    have hrr' : r < r' := hv.2.1
    have hr'a : r' ≤ a := hv.2.2.1
    have haa' : a < a' := hv.2.2.2
    -- Express both `P(z')` and `P(z)` using `treeMeasure_insRank_past_and_tail`
    let A_past : Set (Fin (a - 1) → ℕ) :=
      {f | PastRecordCond n z' (fun k => if hk : k < a - 1 then f ⟨k, hk⟩ else 0)}
    have hE_prev : ({ω : Clocks | ∀ i : Fin (n + 1), record i.1 ω = z' i} : Set Clocks)
        =ᵐ[treeMeasure]
        {ω | (fun k : Fin (a - 1) => insRank k.1 ω) ∈ A_past ∧
          ∀ k, a - 1 ≤ k → r < insRank k ω} := by
      filter_upwards [provisional_lengths_regular] with ω ⟨hinj, hmax⟩
      change (∀ i : Fin (n + 1), record i.1 ω = z' i) ↔ _
      rw [record_prefix_iff_past_and_tail hinj hmax hv.1]
      refine and_congr ?_ Iff.rfl
      exact pastRecordCond_depends_lt hv.1 (fun k hk => by
        have hk' : k < a - 1 := hk
        simp [hk'])
    have hP_prev : treeMeasure {ω | ∀ i : Fin (n + 1), record i.1 ω = z' i} =
        treeMeasure {ω | (fun k : Fin (a - 1) => insRank k.1 ω) ∈ A_past} *
          ENNReal.ofReal (tailProbReal (a - 1) r) := by
      rw [measure_congr hE_prev, treeMeasure_insRank_past_and_tail (a - 1) r (by omega) A_past]
    let A_ext : Set (Fin (a' - 1) → ℕ) :=
      {g | PastRecordCond (n + 1) z (fun k => if hk : k < a' - 1 then g ⟨k, hk⟩ else 0)}
    have hE_next : ({ω : Clocks | ∀ i : Fin (n + 2), record i.1 ω = z i} : Set Clocks)
        =ᵐ[treeMeasure]
        {ω | (fun k : Fin (a' - 1) => insRank k.1 ω) ∈ A_ext ∧
          ∀ k, a' - 1 ≤ k → r' < insRank k ω} := by
      filter_upwards [provisional_lengths_regular] with ω ⟨hinj, hmax⟩
      change (∀ i : Fin (n + 2), record i.1 ω = z i) ↔ _
      rw [record_prefix_iff_past_and_tail hinj hmax hv]
      refine and_congr ?_ Iff.rfl
      exact pastRecordCond_depends_lt hv (fun k hk => by
        have hk' : k < a' - 1 := hk
        simp [hk'])
    have hP_next : treeMeasure {ω | ∀ i : Fin (n + 2), record i.1 ω = z i} =
        treeMeasure {ω | (fun k : Fin (a' - 1) => insRank k.1 ω) ∈ A_ext} *
          ENNReal.ofReal (tailProbReal (a' - 1) r') := by
      rw [measure_congr hE_next, treeMeasure_insRank_past_and_tail (a' - 1) r' (by omega) A_ext]
    -- Factor `P(A_ext)` into `P(A_past) * P(window [a-1, a'-2) ≥ r') * P(insRank (a'-2) = r')`
    have hA_ext_split : treeMeasure {ω | (fun k : Fin (a' - 1) => insRank k.1 ω) ∈ A_ext} =
        treeMeasure {ω | (fun k : Fin (a - 1) => insRank k.1 ω) ∈ A_past ∧
            ∀ k ∈ Finset.Ico (a - 1) (a' - 2), r' - 1 < insRank k ω} *
          insProb (a' - 2) r' := by
      let R1 : Finset (Fin (a' - 2) → ℕ) :=
        Fintype.piFinset fun k : Fin (a' - 2) => Finset.Icc 1 (k.1 + 1)
      have hins_mem : ∀ (ω : Clocks) (k : ℕ), insRank k ω ∈ Finset.Icc 1 (k + 1) := fun ω k => by
        simp only [Finset.mem_Icc]
        refine ⟨Nat.le_add_right 1 _, ?_⟩
        unfold insRank
        have hle : ((Finset.range k).filter fun j =>
            (attachment ω k).2 < (attachment ω j).2).card ≤ k :=
          (Finset.card_filter_le _ _).trans (by simp)
        omega
      classical
      let S1 : Finset (Fin (a' - 2) → ℕ) := R1.filter fun f =>
        (fun k : Fin (a - 1) => f ⟨k.1, by omega⟩) ∈ A_past ∧
        ∀ j : Fin (a' - 2), a - 1 ≤ j.1 → r' ≤ f j
      have hLHS1 : treeMeasure {ω | (fun k : Fin (a' - 1) => insRank k.1 ω) ∈ A_ext} =
          ∑ f ∈ S1, (∏ k : Fin (a' - 2), insProb k.1 (f k)) * insProb (a' - 2) r' := by
        have hunion : {ω : Clocks | (fun k : Fin (a' - 1) => insRank k.1 ω) ∈ A_ext} =
            ⋃ f ∈ S1, {ω : Clocks | ∀ k : Fin (a' - 1),
              insRank k.1 ω = if hk : k.1 < a' - 2 then f ⟨k.1, hk⟩ else r'} := by
          ext ω
          simp only [mem_ofPred_eq, mem_iUnion, S1, Finset.mem_filter, R1, Fintype.mem_piFinset,
            exists_prop]
          constructor
          · intro hExt
            have hpc : PastRecordCond (n + 1) z (fun k => insRank k ω) :=
              (pastRecordCond_depends_lt hv (fun k hk => by
                have hk' : k < a' - 1 := hk; simp [hk'])).mpr hExt
            refine ⟨fun k : Fin (a' - 2) => insRank k.1 ω, ⟨fun k => hins_mem ω k.1, ?_, ?_⟩,
              fun k => ?_⟩
            · exact (pastRecordCond_depends_lt hv.1 (fun k hk => by
                have hk' : k < a - 1 := hk; simp [hk'])).mp hpc.1
            · intro j hj; exact hpc.2.1 j.1 hj j.2
            · by_cases hk : k.1 < a' - 2
              · simp [hk]
              · have hk_eq : k.1 = a' - 2 := by omega
                have hlast : insRank (a' - 2) ω = r' := hpc.2.2
                simp only [hk, ↓reduceDIte]
                rw [hk_eq, hlast]
          · rintro ⟨f, ⟨_, hAp, hmid⟩, hf⟩
            have hpc_past : PastRecordCond n z' (fun k => insRank k ω) := by
              refine (pastRecordCond_depends_lt hv.1 (fun k hk => ?_)).mpr hAp
              have hk' : k < a - 1 := hk
              have hlt : k < a' - 2 := by omega
              have h1 := hf ⟨k, by omega⟩
              simp only [hlt, ↓reduceDIte] at h1
              simp only [hk', ↓reduceDIte]
              exact h1
            have hpc_mid : ∀ j, a - 1 ≤ j → j < a' - 2 → r' ≤ insRank j ω := by
              intro j hj1 hj2
              have := hf ⟨j, by omega⟩
              simp only [hj2, ↓reduceDIte] at this
              rw [this]; exact hmid ⟨j, hj2⟩ hj1
            have hpc_last : insRank (a' - 2) ω = r' := by
              have := hf ⟨a' - 2, by omega⟩
              simp only [lt_irrefl, ↓reduceDIte] at this
              exact this
            exact (pastRecordCond_depends_lt hv (fun k hk => by
              have hk' : k < a' - 1 := hk; simp [hk'])).mp
              ⟨hpc_past, hpc_mid, hpc_last⟩
        have hdisj : Set.PairwiseDisjoint (S1 : Set (Fin (a' - 2) → ℕ))
            (fun f => {ω : Clocks | ∀ k : Fin (a' - 1),
              insRank k.1 ω = if hk : k.1 < a' - 2 then f ⟨k.1, hk⟩ else r'}) := by
          intro f1 _ f2 _ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h1 h2; apply hne; funext k
          have ha := h1 ⟨k.1, by omega⟩
          have hb := h2 ⟨k.1, by omega⟩
          simp only [k.2, ↓reduceDIte] at ha hb
          exact ha.symm.trans hb
        have hmeas : ∀ f ∈ S1, MeasurableSet {ω : Clocks | ∀ k : Fin (a' - 1),
            insRank k.1 ω = if hk : k.1 < a' - 2 then f ⟨k.1, hk⟩ else r'} := fun f _ => by
          have hEq : {ω : Clocks | ∀ k : Fin (a' - 1),
              insRank k.1 ω = if hk : k.1 < a' - 2 then f ⟨k.1, hk⟩ else r'} =
              ⋂ k : Fin (a' - 1),
                insRank k.1 ⁻¹' {if hk : k.1 < a' - 2 then f ⟨k.1, hk⟩ else r'} := by
            ext ω; simp
          rw [hEq]
          exact MeasurableSet.iInter fun k =>
            (MeasurableSet.singleton _).preimage (measurable_insRank k.1)
        rw [hunion, measure_biUnion_finset hdisj hmeas]
        simp_rw [treeMeasure_insRank_eq (a' - 1)]
        refine Finset.sum_congr rfl fun f _ => ?_
        have ha'1 : a' - 1 = (a' - 2) + 1 := by omega
        -- Split off `Fin.last (a' - 2)` from `∏ k : Fin (a' - 1)`
        let eFin : Fin ((a' - 2) + 1) ≃ Fin (a' - 1) := finCongr ha'1.symm
        rw [← Equiv.prod_comp eFin, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun k _ => ?_
          simp [eFin, k.2]
        · simp [eFin]
      have hRHS1 : treeMeasure {ω | (fun k : Fin (a - 1) => insRank k.1 ω) ∈ A_past ∧
            ∀ k ∈ Finset.Ico (a - 1) (a' - 2), r' - 1 < insRank k ω} =
          ∑ f ∈ S1, ∏ k : Fin (a' - 2), insProb k.1 (f k) := by
        have hunion : {ω : Clocks | (fun k : Fin (a - 1) => insRank k.1 ω) ∈ A_past ∧
              ∀ k ∈ Finset.Ico (a - 1) (a' - 2), r' - 1 < insRank k ω} =
            ⋃ f ∈ S1, {ω : Clocks | ∀ k : Fin (a' - 2), insRank k.1 ω = f k} := by
          ext ω
          simp only [mem_ofPred_eq, mem_iUnion, S1, Finset.mem_filter, R1, Fintype.mem_piFinset,
            exists_prop]
          constructor
          · rintro ⟨hAp, hwin⟩
            refine ⟨fun k => insRank k.1 ω, ⟨fun k => hins_mem ω k.1, hAp, fun j hj => ?_⟩,
              fun _ => rfl⟩
            have h1 := hwin j.1 (Finset.mem_Ico.mpr ⟨hj, j.2⟩)
            change r' - 1 < insRank j.1 ω at h1
            change r' ≤ insRank j.1 ω
            omega
          · rintro ⟨f, ⟨_, hAp, hmid⟩, hf⟩
            refine ⟨?_, fun k hk => ?_⟩
            · convert hAp using 1
              funext k; exact hf ⟨k.1, by omega⟩
            · have hk1 := (Finset.mem_Ico.mp hk).1
              have hk2 := (Finset.mem_Ico.mp hk).2
              rw [hf ⟨k, hk2⟩]
              have := hmid ⟨k, hk2⟩ hk1
              omega
        have hdisj : Set.PairwiseDisjoint (S1 : Set (Fin (a' - 2) → ℕ))
            (fun f => {ω : Clocks | ∀ k : Fin (a' - 2), insRank k.1 ω = f k}) := by
          intro f1 _ f2 _ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h1 h2; apply hne; funext k; exact (h1 k).symm.trans (h2 k)
        have hmeas : ∀ f ∈ S1, MeasurableSet {ω : Clocks | ∀ k : Fin (a' - 2),
            insRank k.1 ω = f k} := fun f _ => by
          have hEq : {ω : Clocks | ∀ k : Fin (a' - 2), insRank k.1 ω = f k} =
              ⋂ k : Fin (a' - 2), insRank k.1 ⁻¹' {f k} := by ext ω; simp
          rw [hEq]
          exact MeasurableSet.iInter fun k =>
            (MeasurableSet.singleton _).preimage (measurable_insRank k.1)
        rw [hunion, measure_biUnion_finset hdisj hmeas]
        simp_rw [treeMeasure_insRank_eq (a' - 2)]
      rw [hLHS1, ← Finset.sum_mul, hRHS1]
    rw [hP_next, hA_ext_split,
      treeMeasure_insRank_past_and_window (a - 1) (a' - 2) (r' - 1) (by omega) (by omega) A_past,
      hP_prev, recordKernel_apply_singleton hprev_b.1 hprev_b.2]
    rw [mul_assoc, mul_assoc, mul_assoc]
    congr 1
    -- Pure algebraic identity in `ℝ≥0∞`!
    unfold recordStepPMF insProb
    have hstep_cond : r < r' ∧ r' ≤ a ∧ a < a' := ⟨hrr', hr'a, haa'⟩
    have hstep_cond' : (z (Fin.last n).castSucc).1 < (z (Fin.last (n + 1))).1 ∧
        (z (Fin.last (n + 1))).1 ≤ (z (Fin.last n).castSucc).2 ∧
        (z (Fin.last n).castSucc).2 < (z (Fin.last (n + 1))).2 := hstep_cond
    have hcond_ins : 1 ≤ r' ∧ r' ≤ (a' - 2) + 1 := ⟨by omega, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hstep_cond' h),
      ite_eq_left_iff.mpr (fun h => absurd hcond_ins h)]
    change ENNReal.ofReal (tailProbReal (a - 1) (r' - 1) / tailProbReal (a' - 2) (r' - 1)) *
        ((2 * (r' : ℝ≥0∞)) / (((a' - 2 : ℕ) + 1 : ℝ≥0∞) * ((a' - 2 : ℕ) + 2)) *
          ENNReal.ofReal (tailProbReal (a' - 1) r')) =
      ENNReal.ofReal (tailProbReal (a - 1) r) *
        ENNReal.ofReal (rankTail r a (r' - r) *
          (2 * (r' : ℝ) / (((a' : ℝ) + r' - 1) * ((a' : ℝ) + r'))))
    have hins_ofReal : (2 * (r' : ℝ≥0∞)) / (((a' - 2 : ℕ) + 1 : ℝ≥0∞) * ((a' - 2 : ℕ) + 2)) =
        ENNReal.ofReal (2 * (r' : ℝ) / (((a' - 1 : ℕ) : ℝ) * (a' : ℝ))) := by
      rw [ENNReal.ofReal_div_of_pos (by
        have h1 : 1 ≤ a' - 1 := by omega
        have h2 : 1 ≤ a' := by omega
        positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      congr 1
      have h1 : (a' - 2) + 1 = a' - 1 := by omega
      have h2 : (a' - 2) + 2 = a' := by omega
      have hcast1 : (((a' - 2 : ℕ) : ℝ≥0∞) + 1) = ((a' - 1 : ℕ) : ℝ≥0∞) := by
        have := congrArg (fun m : ℕ => (m : ℝ≥0∞)) h1
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hcast2 : (((a' - 2 : ℕ) : ℝ≥0∞) + 2) = (a' : ℝ≥0∞) := by
        have := congrArg (fun m : ℕ => (m : ℝ≥0∞)) h2
        simpa [Nat.cast_add, Nat.cast_ofNat] using this
      rw [hcast1, hcast2]
    rw [hins_ofReal, ← mul_assoc,
      ← ENNReal.ofReal_mul (div_nonneg (tailProbReal_pos _ _).le (tailProbReal_pos _ _).le),
      ← ENNReal.ofReal_mul (mul_nonneg
        (div_nonneg (tailProbReal_pos _ _).le (tailProbReal_pos _ _).le) (by positivity)),
      ← ENNReal.ofReal_mul (tailProbReal_pos _ _).le]
    congr 1
    rw [rankTail_eq_tailProbReal_div hprev_b.1 hprev_b.2 (by omega) (by omega),
      show r + (r' - r) - 1 = r' - 1 by omega]
    -- Show `tailProbReal (a'-1) r' / tailProbReal (a'-2) (r'-1) = (a'-1)*a' / ((a'+r'-1)*(a'+r'))`
    have hratio_a' : tailProbReal (a' - 1) r' / tailProbReal (a' - 2) (r' - 1) =
        (((a' - 1 : ℕ) : ℝ) * (a' : ℝ)) / (((a' : ℝ) + r' - 1) * ((a' : ℝ) + r')) := by
      unfold tailProbReal
      have hsub : a' - 1 - r' = a' - 2 - (r' - 1) := by omega
      have h1 : a' - 1 = (a' - 2) + 1 := by omega
      have h2 : a' - 1 + 1 = a' := by omega
      have h3 : a' - 2 + 1 = a' - 1 := by omega
      have h4 : a' - 1 + 1 + r' = (a' - 2 + 1 + (r' - 1)) + 2 := by omega
      have hf1 : ((a' - 1).factorial : ℝ) = ((a' - 1 : ℕ) : ℝ) * ((a' - 2).factorial : ℝ) := by
        conv_lhs => rw [h1, Nat.factorial_succ]
        have hcast : ((a' - 2 : ℕ) : ℝ) + 1 = ((a' - 1 : ℕ) : ℝ) := by
          have := congrArg (fun m : ℕ => (m : ℝ)) h1
          simpa [Nat.cast_add, Nat.cast_one] using this.symm
        push_cast; rw [hcast]
      have hf2 : ((a' - 1 + 1).factorial : ℝ) = (a' : ℝ) * ((a' - 2 + 1).factorial : ℝ) := by
        rw [h2, h3, show a' = (a' - 1) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hf3 : ((a' - 1 + 1 + r').factorial : ℝ) =
          (((a' : ℝ) + r') * ((a' : ℝ) + r' - 1)) *
            ((a' - 2 + 1 + (r' - 1)).factorial : ℝ) := by
        rw [h4, Nat.factorial_succ, Nat.factorial_succ]
        have hcast1 : ((a' - 2 + 1 + (r' - 1) + 1 : ℕ) : ℝ) = (a' : ℝ) + r' - 1 := by
          have : a' - 2 + 1 + (r' - 1) + 1 = a' + r' - 1 := by omega
          rw [this, Nat.cast_sub (by omega)]; push_cast; ring
        have hcast2 : ((a' - 2 + 1 + (r' - 1) + 2 : ℕ) : ℝ) = (a' : ℝ) + r' := by
          have : a' - 2 + 1 + (r' - 1) + 2 = a' + r' := by omega
          rw [this]; push_cast; ring
        rw [Nat.cast_mul, Nat.cast_mul,
          show ((a' - 2 + 1 + (r' - 1) + 1 + 1 : ℕ) : ℝ) = (a' : ℝ) + r' from hcast2, hcast1]
        ring
      rw [hsub, hf1, hf2, hf3]
      have hf_ne : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m =>
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hne1 : ((a' - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : (a' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne3 : (a' : ℝ) + r' - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast (show 2 ≤ a' by omega)
        linarith [Nat.cast_nonneg (α := ℝ) r']
      have hne4 : (a' : ℝ) + r' ≠ 0 := by
        have : (2 : ℝ) ≤ (a' : ℝ) := by exact_mod_cast (show 2 ≤ a' by omega)
        linarith [Nat.cast_nonneg (α := ℝ) r']
      field_simp [hf_ne, hne1, hne2, hne3, hne4]
    have htp1 : tailProbReal (a - 1) r ≠ 0 := (tailProbReal_pos _ _).ne'
    have htp2 : tailProbReal (a' - 2) (r' - 1) ≠ 0 := (tailProbReal_pos _ _).ne'
    have ha'1_ne : ((a' - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha'_ne : (a' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc tailProbReal (a - 1) (r' - 1) / tailProbReal (a' - 2) (r' - 1) *
          (2 * (r' : ℝ) / (((a' - 1 : ℕ) : ℝ) * (a' : ℝ))) * tailProbReal (a' - 1) r'
      _ = tailProbReal (a - 1) (r' - 1) *
            (2 * (r' : ℝ) / (((a' - 1 : ℕ) : ℝ) * (a' : ℝ))) *
            (tailProbReal (a' - 1) r' / tailProbReal (a' - 2) (r' - 1)) := by ring
      _ = tailProbReal (a - 1) (r' - 1) *
            (2 * (r' : ℝ) / (((a' - 1 : ℕ) : ℝ) * (a' : ℝ))) *
            ((((a' - 1 : ℕ) : ℝ) * (a' : ℝ)) / (((a' : ℝ) + r' - 1) * ((a' : ℝ) + r'))) := by
          rw [hratio_a']
      _ = tailProbReal (a - 1) r *
            (tailProbReal (a - 1) (r' - 1) / tailProbReal (a - 1) r *
              (2 * (r' : ℝ) / (((a' : ℝ) + r' - 1) * ((a' : ℝ) + r')))) := by
          field_simp [htp1, ha'1_ne, ha'_ne]
  · -- Invalid record prefix: both sides are `0`!
    have hLHS_zero : treeMeasure {ω | ∀ i : Fin (n + 2), record i.1 ω = z i} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp provisional_lengths_regular)
      intro ⟨hinj, hmax⟩
      have hv_ω := validRecordPrefix_of_regular hinj hmax (n + 1)
      have hEq : (fun i : Fin (n + 2) => record i.1 ω) = z := funext hω
      exact hv (hEq ▸ hv_ω)
    rw [hLHS_zero]
    by_cases hv_prev : ValidRecordPrefix n (fun i => z i.castSucc)
    · have hprev_b := validRecordPrefix_bounds hv_prev
      rw [recordKernel_apply_singleton hprev_b.1 hprev_b.2]
      unfold recordStepPMF
      have hnot : ¬ ((z (Fin.last n).castSucc).1 < (z (Fin.last (n + 1))).1 ∧
          (z (Fin.last (n + 1))).1 ≤ (z (Fin.last n).castSucc).2 ∧
          (z (Fin.last n).castSucc).2 < (z (Fin.last (n + 1))).2) := fun hc => hv ⟨hv_prev, hc⟩
      simp [hnot]
    · have hprev_zero : treeMeasure {ω | ∀ i : Fin (n + 1), record i.1 ω = z i.castSucc} = 0 := by
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp provisional_lengths_regular)
        intro ⟨hinj, hmax⟩
        have hv_ω := validRecordPrefix_of_regular hinj hmax n
        have hEq : (fun i : Fin (n + 1) => record i.1 ω) = fun i => z i.castSucc := funext hω
        exact hv_prev (hEq ▸ hv_ω)
      rw [hprev_zero, zero_mul]

private lemma record_hasLaw_markovChainMeasure :
    HasLaw (fun ω i => record i ω)
      (markovChainMeasure recordKernel (treeMeasure.map (record 0))) treeMeasure := by
  have hmeas_path : Measurable (fun (ω : Clocks) (i : ℕ) => record i ω) :=
    Measurable.of_eval measurable_record
  have hprob0 : IsProbabilityMeasure (treeMeasure.map (record 0)) :=
    ⟨by rw [Measure.map_apply (measurable_record 0) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨hmeas_path.aemeasurable, ?_⟩
  let μ₁ : Measure (ℕ → ℕ × ℕ) := treeMeasure.map (fun ω i => record i ω)
  let μ₂ : Measure (ℕ → ℕ × ℕ) := markovChainMeasure recordKernel (treeMeasure.map (record 0))
  -- Show `μ₁.map (frestrictLe n) = μ₂.map (frestrictLe n)` for all `n : ℕ`
  have hfin : ∀ n : ℕ, ∀ z : Fin (n + 1) → ℕ × ℕ,
      μ₁ {p | ∀ i : Fin (n + 1), p i.1 = z i} = μ₂ {p | ∀ i : Fin (n + 1), p i.1 = z i} := by
    intro n
    induction n with
    | zero =>
      intro z
      have hS : MeasurableSet {p : ℕ → ℕ × ℕ | ∀ i : Fin 1, p i.1 = z i} := by
        have hEq : {p : ℕ → ℕ × ℕ | ∀ i : Fin 1, p i.1 = z i} =
            (fun p : ℕ → ℕ × ℕ => p 0) ⁻¹' {z 0} := by
          ext p; simp [Fin.forall_fin_one]
        rw [hEq]
        exact (MeasurableSet.singleton _).preimage (measurable_pi_apply 0)
      have h1 : μ₁ {p | ∀ i : Fin 1, p i.1 = z i} = (treeMeasure.map (record 0)) {z 0} := by
        dsimp only [μ₁]
        rw [Measure.map_apply hmeas_path hS,
          Measure.map_apply (measurable_record 0) (MeasurableSet.singleton _)]
        congr 1; ext ω; simp [Fin.forall_fin_one]
      have h2 : μ₂ {p | ∀ i : Fin 1, p i.1 = z i} = (treeMeasure.map (record 0)) {z 0} := by
        have hinit := markovChainMeasure_initial_distribution recordKernel
          (treeMeasure.map (record 0))
        rw [← hinit, Measure.map_apply (measurable_pi_apply 0) (MeasurableSet.singleton _)]
        congr 1; ext p; simp [Fin.forall_fin_one]
      exact h1.trans h2.symm
    | succ n ih =>
      intro z
      have hS_next : MeasurableSet {p : ℕ → ℕ × ℕ | ∀ i : Fin (n + 2), p i.1 = z i} := by
        have hEq : {p : ℕ → ℕ × ℕ | ∀ i : Fin (n + 2), p i.1 = z i} =
            ⋂ i : Fin (n + 2), (fun p : ℕ → ℕ × ℕ => p i.1) ⁻¹' {z i} := by ext p; simp
        rw [hEq]
        exact MeasurableSet.iInter fun i =>
          (MeasurableSet.singleton _).preimage (measurable_pi_apply i.1)
      have hS_prev : MeasurableSet {p : ℕ → ℕ × ℕ | ∀ i : Fin (n + 1), p i.1 = z i.castSucc} := by
        have hEq : {p : ℕ → ℕ × ℕ | ∀ i : Fin (n + 1), p i.1 = z i.castSucc} =
            ⋂ i : Fin (n + 1), (fun p : ℕ → ℕ × ℕ => p i.1) ⁻¹' {z i.castSucc} := by ext p; simp
        rw [hEq]
        exact MeasurableSet.iInter fun i =>
          (MeasurableSet.singleton _).preimage (measurable_pi_apply i.1)
      have hLHS : μ₁ {p | ∀ i : Fin (n + 2), p i.1 = z i} =
          μ₁ {p | ∀ i : Fin (n + 1), p i.1 = z i.castSucc} *
            recordKernel (z (Fin.last n).castSucc) {z (Fin.last (n + 1))} := by
        dsimp only [μ₁]
        rw [Measure.map_apply hmeas_path hS_next, Measure.map_apply hmeas_path hS_prev]
        exact treeMeasure_record_prefix_step z
      -- Compute `μ₂` step via `Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure`
      have hRHS : μ₂ {p | ∀ i : Fin (n + 2), p i.1 = z i} =
          μ₂ {p | ∀ i : Fin (n + 1), p i.1 = z i.castSucc} *
            recordKernel (z (Fin.last n).castSucc) {z (Fin.last (n + 1))} := by
        let H : Set ((i : ↥(Finset.Iic n)) → ℕ × ℕ) :=
          {h | ∀ i : Fin (n + 1),
            h ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩ = z i.castSucc}
        have hH : MeasurableSet H := MeasurableSet.of_discrete
        have hcp := @Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (fun _ : ℕ => ℕ × ℕ) _ (markovLiftKernel recordKernel) _
          (treeMeasure.map (record 0)) hprob0 n
        have heval := congrArg (fun m => m (H ×ˢ {z (Fin.last (n + 1))})) hcp
        rw [Measure.compProd_apply_prod hH (MeasurableSet.singleton _),
          Measure.map_apply ((Preorder.measurable_frestrictLe n).prodMk
            (measurable_pi_apply (n + 1))) (hH.prod (MeasurableSet.singleton _))] at heval
        have hpre : (fun p : ℕ → ℕ × ℕ => (Preorder.frestrictLe n p, p (n + 1))) ⁻¹'
              (H ×ˢ {z (Fin.last (n + 1))}) = {p | ∀ i : Fin (n + 2), p i.1 = z i} := by
          ext p
          simp only [mem_preimage, mem_prod, H, mem_ofPred_eq, mem_singleton_iff]
          constructor
          · rintro ⟨hp, hl⟩ i
            refine Fin.lastCases ?_ (fun j => hp j) i
            exact hl
          · intro h
            exact ⟨fun j => h j.castSucc, h (Fin.last (n + 1))⟩
        rw [hpre] at heval
        dsimp only [μ₂, markovChainMeasure]
        rw [← heval]
        have hconst : ∫⁻ a in H, markovLiftKernel recordKernel n a {z (Fin.last (n + 1))}
              ∂((Kernel.trajMeasure (X := fun _ : ℕ => ℕ × ℕ) (treeMeasure.map (record 0))
                (markovLiftKernel recordKernel)).map (Preorder.frestrictLe n)) =
            ∫⁻ _ in H, recordKernel (z (Fin.last n).castSucc) {z (Fin.last (n + 1))}
              ∂((Kernel.trajMeasure (X := fun _ : ℕ => ℕ × ℕ) (treeMeasure.map (record 0))
                (markovLiftKernel recordKernel)).map (Preorder.frestrictLe n)) := by
          refine setLIntegral_congr_fun hH fun a ha => ?_
          have hlast : a ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = z (Fin.last n).castSucc := ha (Fin.last n)
          change recordKernel (a ⟨n, Finset.mem_Iic.mpr le_rfl⟩) _ = _
          rw [hlast]
        rw [hconst, setLIntegral_const, mul_comm,
          Measure.map_apply (Preorder.measurable_frestrictLe n) hH]
        congr 1
      rw [hLHS, ih (fun i => z i.castSucc), hRHS]
  -- Deduce `μ₁ = μ₂` from equality on `frestrictLe n` for all `n`
  have hmap_eq : ∀ n : ℕ, μ₁.map (Preorder.frestrictLe n) = μ₂.map (Preorder.frestrictLe n) := by
    intro n
    rw [← Measure.sum_smul_dirac (μ₁.map (Preorder.frestrictLe n)),
      ← Measure.sum_smul_dirac (μ₂.map (Preorder.frestrictLe n))]
    congr 1; funext h
    congr 1
    let z : Fin (n + 1) → ℕ × ℕ := fun i => h ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
    have hpre : Preorder.frestrictLe (π := fun _ : ℕ => ℕ × ℕ) n ⁻¹' {h} =
        {p : ℕ → ℕ × ℕ | ∀ i : Fin (n + 1), p i.1 = z i} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, z]
      constructor
      · intro hp i; exact congrFun hp ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
      · intro hp; funext ⟨k, hk⟩
        exact hp ⟨k, Nat.lt_succ_of_le (Finset.mem_Iic.mp hk)⟩
    rw [Measure.map_apply (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton h),
      Measure.map_apply (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton h),
      hpre]
    exact hfin n z
  -- Projective-limit uniqueness on `ℕ → ℕ × ℕ`
  have hpi : IsProjectiveLimit μ₁ (fun I : Finset ℕ => μ₁.map I.restrict) :=
    fun I => rfl
  have hpi2 : IsProjectiveLimit μ₂ (fun I : Finset ℕ => μ₁.map I.restrict) := by
    intro I
    let n := I.sup id
    have hI : I ⊆ Finset.Iic n := fun k hk => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hk)
    let proj : ((i : ↥(Finset.Iic n)) → ℕ × ℕ) → ((i : I) → ℕ × ℕ) :=
      fun f i => f ⟨i.1, hI i.2⟩
    have hproj : Measurable proj := Measurable.of_eval fun i => measurable_pi_apply _
    have hcomp : I.restrict (π := fun _ : ℕ => ℕ × ℕ) =
        proj ∘ Preorder.frestrictLe (π := fun _ : ℕ => ℕ × ℕ) n := by
      funext p; rfl
    dsimp only
    rw [hcomp, ← Measure.map_map hproj (Preorder.measurable_frestrictLe n),
      ← Measure.map_map hproj (Preorder.measurable_frestrictLe n), hmap_eq n]
  exact hpi.unique hpi2

/-- From the provisional lengths of labels $2,3,\ldots$, first take the label of the longest
length, then the label of the longest strictly after the previous label. Write $A_i$ for
the selected label and $R_i$ for the rank of its length among all lengths, largest first.
These records $(R_i,A_i)$ form a homogeneous Markov chain with
$R_1=1$. For $n\ge 2$, $P(A_1=n)=2/(n(n+1))$ and $P(A_1\ge n)=2/n$.
From $(r,a)$ with $1\le r<a$, the next record $(r',a')$ satisfies $r<r'\le a<a'$.
For $1\le x\le a-r$ the conditional survival of the rank increment is

$$
P(r'\ge r+x\mid r,a)=\binom{2a-1}{a-r-x}\big/\binom{2a-1}{a-r-1}.
$$

Given also the next rank $r'$, the arrival survival for $y\ge 1$ is
$P(a'\ge a+y\mid r,a,r')=(a+r')/(a+r'+y-1)$. The kernel identity multiplies this
factor by the mass of $r'$ to avoid conditioning on a null event.

Source: Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3),
§3, Theorem 1 and (3.2)–(3.5). -/
public theorem record_chain_law :
    (∀ᵐ ω ∂treeMeasure, (record 0 ω).1 = 1 ∧ ∀ i,
      (record i ω).1 < (record i ω).2 ∧
      (record i ω).1 < (record (i+1) ω).1 ∧ (record (i+1) ω).1 ≤ (record i ω).2 ∧
      (record i ω).2 < (record (i+1) ω).2) ∧
    (∀ n : ℕ, 2 ≤ n → treeMeasure.real {ω | (record 0 ω).2 = n} = 2 / (n * (n + 1 : ℝ))) ∧
    (∀ n : ℕ, 2 ≤ n → treeMeasure.real {ω | n ≤ (record 0 ω).2} = 2 / n) ∧
    ∃ (κ : Kernel (ℕ × ℕ) (ℕ × ℕ)) (_ : IsMarkovKernel κ),
      HasLaw (fun ω i => record i ω) (markovChainMeasure κ (treeMeasure.map (record 0)))
        treeMeasure ∧
      ∀ r a : ℕ, 1 ≤ r → r < a →
        (∀ x : ℕ, (κ (r, a)).real {z | r + x ≤ z.1} = rankTail r a x) ∧
        ∀ r' y : ℕ, r < r' → r' ≤ a → 1 ≤ y →
          (κ (r, a)).real {z | z.1 = r' ∧ a + y ≤ z.2} =
            (κ (r, a)).real {z | z.1 = r'} * arrivalTail a r' y := by
  have hord : ∀ᵐ ω ∂treeMeasure, (record 0 ω).1 = 1 ∧ ∀ i,
      (record i ω).1 < (record i ω).2 ∧
      (record i ω).1 < (record (i + 1) ω).1 ∧ (record (i + 1) ω).1 ≤ (record i ω).2 ∧
      (record i ω).2 < (record (i + 1) ω).2 := by
    filter_upwards [provisional_lengths_regular] with ω ⟨hinj, hmax⟩
    exact record_regular_order hinj hmax
  have hA1_eq : ∀ n : ℕ, 2 ≤ n →
      treeMeasure {ω | (record 0 ω).2 = n} = ENNReal.ofReal (2 / ((n : ℝ) * (n + 1))) := by
    intro n hn
    let z : Fin 1 → ℕ × ℕ := fun _ => (1, n)
    have hv : ValidRecordPrefix 0 z := ⟨rfl, hn⟩
    let A0 : Set (Fin (n - 1) → ℕ) := {f | f ⟨n - 2, by omega⟩ = 1}
    have hae : ({ω : Clocks | (record 0 ω).2 = n} : Set Clocks) =ᵐ[treeMeasure]
        {ω | (fun k : Fin (n - 1) => insRank k.1 ω) ∈ A0 ∧ ∀ k, n - 1 ≤ k → 1 < insRank k ω} := by
      filter_upwards [provisional_lengths_regular] with ω ⟨hinj, hmax⟩
      have h1 := (record_regular_order hinj hmax).1
      change (record 0 ω).2 = n ↔ _
      have hiff := record_prefix_iff_past_and_tail hinj hmax hv
      have heq0 : (record 0 ω).2 = n ↔ ∀ i : Fin 1, record i.1 ω = z i := by
        simp only [Fin.forall_fin_one, z]
        constructor
        · intro h2; exact Prod.ext h1 h2
        · intro h; exact congrArg Prod.snd h
      rw [heq0, hiff]
      simp [PastRecordCond, A0, z]
    rw [measure_congr hae, treeMeasure_insRank_past_and_tail (n - 1) 1 (by omega) A0]
    have hPA0 : treeMeasure {ω | (fun k : Fin (n - 1) => insRank k.1 ω) ∈ A0} =
        insProb (n - 2) 1 := by
      have hset : {ω : Clocks | (fun k : Fin (n - 1) => insRank k.1 ω) ∈ A0} =
          {ω : Clocks | insRank (n - 2) ω = 1} := rfl
      rw [hset]
      have hle1 := treeMeasure_insRank_le (n - 2) 1 (by omega)
      have hset1 : {ω : Clocks | insRank (n - 2) ω = 1} = {ω : Clocks | insRank (n - 2) ω ≤ 1} := by
        ext ω; simp only [mem_ofPred_eq]; have := Nat.le_add_right 1
          ((Finset.range (n - 2)).filter fun j =>
            (attachment ω (n - 2)).2 < (attachment ω j).2).card
        change insRank (n - 2) ω = 1 ↔ insRank (n - 2) ω ≤ 1
        have hge : 1 ≤ insRank (n - 2) ω := Nat.le_add_right 1 _
        omega
      rw [hset1, hle1]
      unfold insProb
      simp only [le_refl, show 1 ≤ (n - 2) + 1 by omega, and_self, ↓reduceIte, Nat.cast_one,
        mul_one]
      norm_num
    rw [hPA0, tailProbReal_one (n - 1) (by omega)]
    unfold insProb
    simp only [le_refl, show 1 ≤ (n - 2) + 1 by omega, and_self, ↓reduceIte, Nat.cast_one, mul_one]
    have hcast : (2 : ℝ≥0∞) / (((n - 2 : ℕ) + 1 : ℝ≥0∞) * ((n - 2 : ℕ) + 2)) =
        ENNReal.ofReal (2 / (((n - 1 : ℕ) : ℝ) * (n : ℝ))) := by
      rw [ENNReal.ofReal_div_of_pos (by
        have h1 : 1 ≤ n - 1 := by omega
        have h2 : 1 ≤ n := by omega
        positivity),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      congr 1
      have h1 : (n - 2) + 1 = n - 1 := by omega
      have h2 : (n - 2) + 2 = n := by omega
      have hc1 : (((n - 2 : ℕ) : ℝ≥0∞) + 1) = ((n - 1 : ℕ) : ℝ≥0∞) := by
        have := congrArg (fun m : ℕ => (m : ℝ≥0∞)) h1
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hc2 : (((n - 2 : ℕ) : ℝ≥0∞) + 2) = (n : ℝ≥0∞) := by
        have := congrArg (fun m : ℕ => (m : ℝ≥0∞)) h2
        simpa [Nat.cast_add, Nat.cast_ofNat] using this
      rw [hc1, hc2]
    rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
      simpa using this
    have hpos1 : (n - 1 : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpos2 : (n : ℝ) ≠ 0 := by positivity
    have hpos3 : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [hnm1]
    have : (n : ℝ) - 1 + 2 = n + 1 := by ring
    rw [this]
    field_simp [hpos1, hpos2, hpos3]
  have hA1_real : ∀ n : ℕ, 2 ≤ n →
      treeMeasure.real {ω | (record 0 ω).2 = n} = 2 / (n * (n + 1 : ℝ)) := fun n hn => by
    rw [Measure.real, hA1_eq n hn, ENNReal.toReal_ofReal (by positivity)]
  have hA1_tail : ∀ n : ℕ, 2 ≤ n →
      treeMeasure.real {ω | n ≤ (record 0 ω).2} = 2 / n := fun n hn => by
    have hunion : {ω : Clocks | n ≤ (record 0 ω).2} =
        ⋃ k : ℕ, {ω : Clocks | (record 0 ω).2 = n + k} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h; exact ⟨(record 0 ω).2 - n, by omega⟩
      · rintro ⟨k, hk⟩; omega
    have hdisj : Pairwise (Function.onFun Disjoint
        fun k : ℕ => {ω : Clocks | (record 0 ω).2 = n + k}) := by
      intro k1 k2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [mem_ofPred_eq] at h1 h2
      omega
    have hmeas : ∀ k : ℕ, MeasurableSet {ω : Clocks | (record 0 ω).2 = n + k} := fun k =>
      (MeasurableSet.singleton (n + k)).preimage (measurable_snd.comp (measurable_record 0))
    rw [Measure.real, hunion, measure_iUnion hdisj hmeas]
    simp_rw [fun k => hA1_eq (n + k) (by omega)]
    have hsum : ∑' k : ℕ, ENNReal.ofReal (2 / (((n + k : ℕ) : ℝ) * ((n + k : ℕ) + 1))) =
        ENNReal.ofReal (2 / (n : ℝ)) := by
      have hterm : ∀ k : ℕ,
          ENNReal.ofReal (2 / (((n + k : ℕ) : ℝ) * ((n + k : ℕ) + 1))) =
            ENNReal.ofReal 2 * ENNReal.ofReal (1 / (((n + k : ℕ) : ℝ) * ((n + k + 1 : ℕ) : ℝ))) :=
        fun k => by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; push_cast; ring
      simp_rw [hterm, ENNReal.tsum_mul_left, tsum_inv_consecutive n (by omega)]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [hsum, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hord, hA1_real, hA1_tail, recordKernel, inferInstance,
    record_hasLaw_markovChainMeasure, ?_⟩
  intro r a hr hra
  constructor
  · intro x
    rw [Measure.real, recordKernel_tail_ge hr hra, ENNReal.toReal_ofReal (rankTail_nonneg _ _ _)]
  · intro r' y hrr' hr'a hy
    have hLHS : recordKernel (r, a) {z | z.1 = r' ∧ a + y ≤ z.2} =
        ENNReal.ofReal (rankTail r a (r' - r) * (2 * (r' : ℝ) / ((a : ℝ) + r' + y - 1))) := by
      rw [recordKernel_apply_set hr hra, tsum_prod',
        tsum_eq_single r' (fun u hu => tsum_eq_zero_iff.mpr fun v => by simp [Set.indicator, hu])]
      have hEq : (∑' v : ℕ, ({z : ℕ × ℕ | z.1 = r' ∧ a + y ≤ z.2}).indicator
            (fun w => recordStepPMF r a w.1 w.2) (r', v)) =
          ∑' v : ℕ, if a + y ≤ v then recordStepPMF r a r' v else 0 := by
        refine tsum_congr fun v => by simp [Set.indicator]
      rw [hEq, tsum_recordStepPMF_ge hrr' hr'a hy]
    have hM : recordKernel (r, a) {z | z.1 = r'} =
        ENNReal.ofReal (rankTail r a (r' - r) * (2 * (r' : ℝ) / ((a : ℝ) + r'))) := by
      rw [recordKernel_fst_eq hr hra hrr' hr'a, rankTail_sub_succ hr hrr' hr'a]
    rw [Measure.real, hLHS, ENNReal.toReal_ofReal (by
      have hpos_den : (0 : ℝ) < (a : ℝ) + r' + y - 1 := by
        have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
        linarith [Nat.cast_nonneg (α := ℝ) r']
      exact mul_nonneg (rankTail_nonneg _ _ _) (div_nonneg (by positivity) hpos_den.le)),
      Measure.real, hM, ENNReal.toReal_ofReal (mul_nonneg (rankTail_nonneg _ _ _) (by positivity))]
    unfold arrivalTail
    have hy0 : y ≠ 0 := by omega
    simp only [hy0, ↓reduceIte]
    have hpos : (a : ℝ) + r' ≠ 0 := by
      have : 0 < a := by omega
      positivity
    field_simp [hpos]

/-! ### Section 5: `record_scaling_limit` -/

/-! #### Part 5A: Stationary law, marginals, shift invariance, and Markov kernel of `limitPair` -/

private lemma measurable_xi (k : ℕ) : Measurable (fun u : (ℕ ⊕ ℕ) → ℝ => xi u k) := by
  induction k with
  | zero => exact measurable_pi_apply (Sum.inl 0)
  | succ k ih =>
    exact (ih.add (measurable_pi_apply (Sum.inl (k + 1)))).mul
      (measurable_pi_apply (Sum.inr k))

private lemma measurable_limitPair (j : ℕ) : Measurable (limitPair j) :=
  (measurable_xi (j + 1)).prodMk (measurable_pi_apply (Sum.inr j))

private lemma measurable_limitPair_path :
    Measurable (fun (u : (ℕ ⊕ ℕ) → ℝ) (j : ℕ) => limitPair j u) :=
  Measurable.of_eval measurable_limitPair

private noncomputable def unif01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure unif01 :=
  ⟨by simp [unif01, Real.volume_Ioo]⟩

private noncomputable def innovLaw : Measure (ℝ × ℝ) := (expMeasure 1).prod unif01

private instance : IsProbabilityMeasure innovLaw := by
  unfold innovLaw; infer_instance

private noncomputable def limitStepKernel : Kernel ℝ (ℝ × ℝ) :=
  (Kernel.id ×ₖ Kernel.const ℝ innovLaw).map
    (fun p : ℝ × ℝ × ℝ => ((p.1 + p.2.1) * p.2.2, p.2.2))

private instance : IsMarkovKernel limitStepKernel := by
  unfold limitStepKernel
  exact Kernel.IsMarkovKernel.map _
    (((measurable_fst.add (measurable_fst.comp measurable_snd)).mul
      (measurable_snd.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

private noncomputable def limitPairKernel : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  limitStepKernel.comap Prod.fst measurable_fst

private instance : IsMarkovKernel limitPairKernel := by
  unfold limitPairKernel; infer_instance

private lemma limitStepKernel_apply (x : ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    limitStepKernel x S = innovLaw {p : ℝ × ℝ | ((x + p.1) * p.2, p.2) ∈ S} := by
  unfold limitStepKernel
  have hmeas_f : Measurable (fun p : ℝ × ℝ × ℝ => ((p.1 + p.2.1) * p.2.2, p.2.2)) :=
    ((measurable_fst.add (measurable_fst.comp measurable_snd)).mul
      (measurable_snd.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  rw [Kernel.map_apply' _ hmeas_f x hS, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod]
  rw [Measure.map_apply (measurable_prodMk_left (x := x)) (hS.preimage hmeas_f)]
  rfl

private noncomputable def gamma2Density (u : ℝ) : ℝ≥0∞ :=
  if 0 < u then ENNReal.ofReal (u * Real.exp (-u)) else 0

private lemma measurable_gamma2Density : Measurable gamma2Density :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (ENNReal.measurable_ofReal.comp
      (measurable_id.mul (Real.measurable_exp.comp measurable_id.neg)))
    measurable_const

private lemma measurable_pairDensity : Measurable pairDensity := by
  unfold pairDensity
  exact Measurable.ite
    ((measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)))
    (ENNReal.measurable_ofReal.comp
      ((measurable_fst.div (measurable_snd.pow_const 2)).mul
        (Real.measurable_exp.comp (measurable_fst.neg.div measurable_snd))))
    measurable_const

private lemma expMeasure_one_add_expMeasure_one :
    ((expMeasure 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      volume.withDensity gamma2Density := by
  ext S hS
  have hadd_m : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [Measure.map_apply hadd_m hS, Measure.prod_apply (hS.preimage hadd_m), withDensity_apply _ hS]
  have hmeas_in : Measurable fun x : ℝ =>
      expMeasure 1 (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S)) := by
    have hm := Measurable.lintegral_prod_right' (ν := expMeasure 1)
      (measurable_one.indicator (hS.preimage hadd_m))
    convert hm using 1
    funext x
    rw [← lintegral_indicator_one
      ((hS.preimage hadd_m).preimage (measurable_prodMk_left (x := x)))]
    rfl
  rw [lintegral_expMeasure_one hmeas_in]
  have hinner : ∀ x : ℝ,
      expMeasure 1 (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S)) =
        ∫⁻ u in Ioi x, ENNReal.ofReal (Real.exp (-(u - x))) * S.indicator 1 u := by
    intro x
    have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S) = (fun y => x + y) ⁻¹' S := rfl
    have hm_addx : Measurable (fun y : ℝ => x + y) := measurable_const.add measurable_id
    rw [hpre, ← lintegral_indicator_one (hS.preimage hm_addx),
      lintegral_expMeasure_one (measurable_one.indicator (hS.preimage hm_addx)),
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    rw [← MeasureTheory.lintegral_add_left_eq_self (μ := volume)
      (fun y => (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-y)) *
        ((fun y => x + y) ⁻¹' S).indicator 1 y) y) (-x)]
    congr 1; funext u
    by_cases hu : x < u
    · have hu' : 0 < -x + u := by linarith
      have h1 : x + (-x + u) = u := by ring
      have h2 : -(-x + u) = -(u - x) := by ring
      by_cases huS : u ∈ S <;> simp [hu, hu', h1, h2, huS]
    · have hu' : ¬ 0 < -x + u := by linarith
      simp [hu, hu']
  simp_rw [hinner]
  have hstep : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) *
        (∫⁻ u in Ioi x, ENNReal.ofReal (Real.exp (-(u - x))) * S.indicator 1 u) =
      ∫⁻ x, ∫⁻ u, (if 0 < x ∧ x < u then
        ENNReal.ofReal (Real.exp (-u)) * S.indicator 1 u else 0) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; funext x
    by_cases hx : 0 < x
    · simp only [mem_Ioi, hx, Set.indicator_of_mem, true_and]
      have hm_u : Measurable (fun u : ℝ =>
          (Ioi x).indicator (fun u => ENNReal.ofReal (Real.exp (-(u - x))) * S.indicator 1 u) u) :=
        ((ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_id.sub measurable_const).neg)).mul
          (measurable_one.indicator hS)).indicator measurableSet_Ioi
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul _ hm_u]
      congr 1; funext u
      by_cases hxu : x < u
      · simp only [mem_Ioi, hxu, Set.indicator_of_mem, ↓reduceIte]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      · simp [hxu]
    · simp [hx]
  rw [hstep]
  have hmeas_2 : Measurable fun p : ℝ × ℝ =>
      if 0 < p.1 ∧ p.1 < p.2 then ENNReal.ofReal (Real.exp (-p.2)) * S.indicator 1 p.2 else 0 :=
    Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd))
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_snd.neg)).mul
        ((measurable_one.indicator hS).comp measurable_snd))
      measurable_const
  rw [lintegral_lintegral_swap hmeas_2.aemeasurable, ← lintegral_indicator hS]
  congr 1; funext u
  by_cases hu : 0 < u
  · have hEq : (fun x : ℝ => if 0 < x ∧ x < u then
        ENNReal.ofReal (Real.exp (-u)) * S.indicator 1 u else 0) =
        (Ioo (0 : ℝ) u).indicator (fun _ => ENNReal.ofReal (Real.exp (-u)) * S.indicator 1 u) := by
      funext x; by_cases hx : 0 < x ∧ x < u <;> simp [hx]
    rw [hEq, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    by_cases huS : u ∈ S
    · simp only [huS, Set.indicator_of_mem, Pi.one_apply, mul_one, gamma2Density, hu, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    · simp [huS]
  · have hzero : ∀ x : ℝ, ¬ (0 < x ∧ x < u) := fun x ⟨h1, h2⟩ => hu (lt_trans h1 h2)
    have hLHS0 : ∫⁻ x, (if 0 < x ∧ x < u then
        ENNReal.ofReal (Real.exp (-u)) * S.indicator 1 u else 0) = 0 := by
      simp [hzero]
    rw [hLHS0]
    by_cases huS : u ∈ S <;> simp [huS, gamma2Density, hu]

private lemma gamma2_mul_unif01_eq_pairDensity :
    ((volume.withDensity gamma2Density).prod unif01).map (fun p : ℝ × ℝ => (p.1 * p.2, p.2)) =
      volume.withDensity pairDensity := by
  ext S hS
  have hf : Measurable (fun p : ℝ × ℝ => (p.1 * p.2, p.2)) :=
    (measurable_fst.mul measurable_snd).prodMk measurable_snd
  rw [Measure.map_apply hf hS, Measure.prod_apply_symm (hS.preimage hf), withDensity_apply _ hS]
  have hRHS : ∫⁻ p in S, pairDensity p ∂(volume : Measure (ℝ × ℝ)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t)) * S.indicator 1 (s, t) := by
    rw [← lintegral_indicator hS, Measure.volume_eq_prod,
      lintegral_prod_symm _ (measurable_pairDensity.indicator hS).aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    congr 1; funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [ht, Set.indicator_of_mem, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae ?_
      rw [Filter.EventuallyEq]
      have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with s hs
      by_cases hs0 : 0 < s
      · by_cases hmem : (s, t) ∈ S <;> simp [hs0, hs0.le, ht.1, ht.2, hmem, pairDensity]
      · have hle : ¬ 0 ≤ s := fun h => hs0 (lt_of_le_of_ne h (Ne.symm hs))
        by_cases hmem : (s, t) ∈ S <;> simp [hs0, hle, hmem, pairDensity]
    · simp only [ht, Set.indicator_of_notMem, not_false_eq_true]
      have hnot : ∀ s : ℝ, ¬ (0 ≤ s ∧ 0 < t ∧ t < 1) := fun s ⟨_, h1, h2⟩ => ht ⟨h1, h2⟩
      have hzero : ∀ s : ℝ, S.indicator pairDensity (s, t) = 0 := fun s => by
        by_cases hmem : (s, t) ∈ S <;> simp [hmem, pairDensity, hnot s]
      simp [hzero]
  rw [hRHS]
  unfold unif01
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hpre : (fun u : ℝ => (u, t)) ⁻¹' ((fun p : ℝ × ℝ => (p.1 * p.2, p.2)) ⁻¹' S) =
      (fun u : ℝ => (u * t, t)) ⁻¹' S := rfl
  have hm_ut : Measurable (fun u : ℝ => (u * t, t)) :=
    (measurable_id.mul measurable_const).prodMk measurable_const
  rw [hpre, withDensity_apply _ (hS.preimage hm_ut),
    ← lintegral_indicator (hS.preimage hm_ut),
    ← lintegral_indicator measurableSet_Ioi]
  -- Change of variables `s = u * t` via `Real.smul_map_volume_mul_right`
  let f_s : ℝ → ℝ≥0∞ := fun s => (Ioi (0 : ℝ)).indicator
    (fun s => ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t)) * S.indicator 1 (s, t)) s
  have hf_s_meas : Measurable f_s :=
    ((ENNReal.measurable_ofReal.comp
      ((measurable_id.div measurable_const).mul
        (Real.measurable_exp.comp (measurable_id.neg.div measurable_const)))).mul
      ((measurable_one.indicator hS).comp (measurable_id.prodMk measurable_const))).indicator
      measurableSet_Ioi
  have hm_mul : Measurable (fun u : ℝ => u * t) := measurable_id.mul measurable_const
  have hmap_vol : ENNReal.ofReal t • volume.map (fun u : ℝ => u * t) = volume := by
    simpa only [abs_of_pos ht.1] using Real.smul_map_volume_mul_right ht.1.ne'
  have hsub : ENNReal.ofReal t * ∫⁻ u, f_s (u * t) ∂volume = ∫⁻ s, f_s s ∂volume := by
    rw [← lintegral_map hf_s_meas hm_mul, ← smul_eq_mul, ← lintegral_smul_measure, hmap_vol]
  have hf_comp : Measurable (fun u : ℝ => f_s (u * t)) := hf_s_meas.comp hm_mul
  change ∫⁻ u, ((fun u => (u * t, t)) ⁻¹' S).indicator gamma2Density u ∂volume =
    ∫⁻ s, f_s s ∂volume
  rw [← hsub, ← lintegral_const_mul _ hf_comp]
  congr 1; funext u
  dsimp only [f_s]
  have hut : 0 < u * t ↔ 0 < u := mul_pos_iff_of_pos_right ht.1
  by_cases hu : 0 < u
  · have hu' : 0 < u * t := hut.mpr hu
    by_cases hmem : (u * t, t) ∈ S
    · simp only [mem_preimage, hmem, Set.indicator_of_mem, gamma2Density, hu, ↓reduceIte,
        mem_Ioi, hu', Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_mul ht.1.le]
      congr 1
      have ht_ne : t ≠ 0 := ht.1.ne'
      field_simp [ht_ne]
    · simp [hmem, hu']
  · have hu' : ¬ 0 < u * t := fun h => hu (hut.mp h)
    by_cases hmem : (u * t, t) ∈ S <;> simp [hmem, hu, hu', gamma2Density]

private lemma pairDensity_fst_marginal :
    (volume.withDensity pairDensity).map Prod.fst = expMeasure 1 := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (hA.preimage measurable_fst),
    ← lintegral_indicator (hA.preimage measurable_fst), Measure.volume_eq_prod,
    lintegral_prod _ (measurable_pairDensity.indicator (hA.preimage measurable_fst)).aemeasurable,
    ← lintegral_indicator_one hA, lintegral_expMeasure_one (measurable_one.indicator hA),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  rw [Filter.EventuallyEq]
  have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne0] with s hs
  by_cases hs0 : 0 < s
  · simp only [mem_Ioi, hs0, Set.indicator_of_mem]
    by_cases hsA : s ∈ A
    · simp only [hsA, Set.indicator_of_mem, Pi.one_apply, mul_one]
      have hEq_in : (fun t : ℝ => (Prod.fst ⁻¹' A).indicator pairDensity (s, t)) =
          (Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t))) := by
        funext t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · simp [hsA, ht, ht.1, ht.2, hs0.le, pairDensity]
        · have hnot : ¬ (0 < t ∧ t < 1) := ht
          simp [hsA, ht, pairDensity, hnot]
      rw [hEq_in, lintegral_indicator measurableSet_Ioo]
      -- Compute `∫⁻ t in Ioo 0 1, ENNReal.ofReal (s / t ^ 2 * exp (-s / t)) = ofReal (exp (-s))`
      let E : ℕ → Set ℝ := fun N => Ioc (1 / (N + 2 : ℝ)) 1
      have hmono : Monotone E := by
        intro N₁ N₂ hN t ht
        refine ⟨lt_of_le_of_lt ?_ ht.1, ht.2⟩
        exact one_div_le_one_div_of_le (by positivity) (by
          have : (N₁ : ℝ) ≤ N₂ := Nat.cast_le.mpr hN; linarith)
      have hunion : ⋃ N : ℕ, E N = Ioo (0 : ℝ) 1 ∪ {1} := by
        ext t
        simp only [mem_iUnion, E, mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
        constructor
        · rintro ⟨N, h1, h2⟩
          have hpos : (0 : ℝ) < t := lt_trans (by positivity) h1
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hpos, hlt⟩
        · rintro (⟨hpos, hlt⟩ | rfl)
          · obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
            refine ⟨N, ?_, hlt.le⟩
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 < t * (N : ℝ) := by
              rwa [div_lt_iff₀ hpos, mul_comm] at hN
            nlinarith
          · exact ⟨0, by norm_num, le_rfl⟩
      have hvol_eq : (volume.restrict (Ioo (0 : ℝ) 1)) =
          volume.restrict (⋃ N : ℕ, E N) := by
        rw [hunion]
        refine (Measure.restrict_congr_set ?_).symm
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx => ?_) (@Real.volume_singleton 1),
          measure_mono_null (fun x hx => absurd (Or.inl hx.1) hx.2) measure_empty⟩
        rcases hx.1 with h | h
        · exact absurd h hx.2
        · exact h
      have hiSup_eq : ∫⁻ t in ⋃ N : ℕ, E N, ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t)) =
          ⨆ N : ℕ, ∫⁻ t in E N, ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t)) := by
        have hmeas_f : Measurable (fun t : ℝ => ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t))) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_const.div (measurable_id.pow_const 2)).mul
              (Real.measurable_exp.comp (measurable_const.div measurable_id)))
        rw [← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
        have hind_eq : (⋃ N : ℕ, E N).indicator
              (fun t : ℝ => ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t))) =
            fun t => ⨆ N : ℕ, (E N).indicator
              (fun t : ℝ => ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t))) t := by
          funext t
          by_cases ht : t ∈ ⋃ N : ℕ, E N
          · simp only [Set.indicator_of_mem ht]
            rcases mem_iUnion.mp ht with ⟨N₀, hN₀⟩
            refine le_antisymm ?_ (iSup_le fun N => by
              by_cases hN : t ∈ E N <;> simp [hN])
            exact le_iSup_of_le N₀ (by simp [hN₀])
          · simp only [Set.indicator_of_notMem ht]
            symm
            refine ENNReal.iSup_eq_zero.mpr fun N => ?_
            have hnot : t ∉ E N := fun h => ht (mem_iUnion.mpr ⟨N, h⟩)
            simp [hnot]
        rw [hind_eq, lintegral_iSup (fun N => hmeas_f.indicator measurableSet_Ioc)
          (fun N₁ N₂ hN t => Set.indicator_le_indicator_of_subset (hmono hN) (fun _ => bot_le) t)]
        exact iSup_congr fun N => lintegral_indicator measurableSet_Ioc _
      rw [hvol_eq, hiSup_eq]
      have hpiece : ∀ N : ℕ,
          ∫⁻ t in E N, ENNReal.ofReal (s / t ^ 2 * Real.exp (-s / t)) =
            ENNReal.ofReal (Real.exp (-s) - Real.exp (-s * (N + 2 : ℝ))) := by
        intro N
        let a : ℝ := 1 / (N + 2 : ℝ)
        have ha_pos : 0 < a := by positivity
        have ha_le : a ≤ 1 := by
          dsimp only [a]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
        have hderiv : ∀ t ∈ uIcc a 1,
            HasDerivAt (fun x : ℝ => Real.exp (-s / x)) (s / t ^ 2 * Real.exp (-s / t)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le ha_pos (by
            rw [Set.uIcc_of_le ha_le] at ht; exact ht.1)
          have h1 : HasDerivAt (fun x : ℝ => -s / x) (s / t ^ 2) t := by
            have hinv := hasDerivAt_inv ht_pos.ne'
            have hmul := hinv.const_mul (-s)
            convert hmul using 1
            · funext x; ring
            · ring
          convert h1.exp using 1
          ring
        have hcont : ContinuousOn (fun t : ℝ => s / t ^ 2 * Real.exp (-s / t)) (uIcc a 1) := by
          rw [Set.uIcc_of_le ha_le]
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
          exact ((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')).mul
            (Real.continuous_exp.continuousAt.comp
              (continuousAt_const.div continuousAt_id ht_pos.ne'))).continuousWithinAt
        have hint : IntervalIntegrable (fun t : ℝ => s / t ^ 2 * Real.exp (-s / t)) volume a 1 :=
          hcont.intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        have hintOn : IntegrableOn (fun t : ℝ => s / t ^ 2 * Real.exp (-s / t)) (Ioc a 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le).mp hint
        rw [← ofReal_integral_eq_lintegral_ofReal hintOn
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by positivity),
          ← intervalIntegral.integral_of_le ha_le, hftc]
        congr 1
        dsimp only [a]
        have : -s / (1 / (N + 2 : ℝ)) = -s * (N + 2 : ℝ) := by field_simp
        rw [div_one, this]
      simp_rw [hpiece]
      -- `⨆ N, ENNReal.ofReal (exp (-s) - exp (-s * (N + 2))) = ENNReal.ofReal (exp (-s))`
      have hmono_val : Monotone (fun N : ℕ =>
          ENNReal.ofReal (Real.exp (-s) - Real.exp (-s * (N + 2 : ℝ)))) := by
        intro N₁ N₂ hN
        refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.mpr ?_) _)
        have : (N₁ : ℝ) ≤ N₂ := Nat.cast_le.mpr hN
        nlinarith
      have htend : Tendsto (fun N : ℕ =>
            ENNReal.ofReal (Real.exp (-s) - Real.exp (-s * (N + 2 : ℝ)))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-s)))) := by
        have h1 : Tendsto (fun N : ℕ => Real.exp (-s * (N + 2 : ℝ))) atTop (𝓝 0) := by
          have hneg : Tendsto (fun N : ℕ => -s * ((N : ℝ) + 2)) atTop atBot := by
            have hadd : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
              Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
            exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hadd
          exact Real.tendsto_exp_atBot.comp hneg
        have hsub : Tendsto (fun N : ℕ => Real.exp (-s) - Real.exp (-s * (N + 2 : ℝ))) atTop
            (𝓝 (Real.exp (-s))) := by
          simpa using tendsto_const_nhds.sub h1
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
      exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend
    · simp only [hsA, Set.indicator_of_notMem, not_false_eq_true, mul_zero]
      have hzero : ∀ t : ℝ, (Prod.fst ⁻¹' A).indicator pairDensity (s, t) = 0 := fun t => by
        simp [hsA]
      simp [hzero]
  · have hle : ¬ 0 ≤ s := fun h => hs0 (lt_of_le_of_ne h (Ne.symm hs))
    simp only [mem_Ioi, hs0, Set.indicator_of_notMem, not_false_eq_true]
    have hzero : ∀ t : ℝ, (Prod.fst ⁻¹' A).indicator pairDensity (s, t) = 0 := fun t => by
      by_cases hsA : s ∈ A <;> simp [hsA, pairDensity, hle]
    simp [hzero]

private lemma limitMeasure_split_at (k : ℕ) :
    limitMeasure.map (fun u : (ℕ ⊕ ℕ) → ℝ =>
        (fun p : {q : ℕ ⊕ ℕ // q ≠ Sum.inl (k + 1) ∧ q ≠ Sum.inr k} => u p.1,
          (u (Sum.inl (k + 1)), u (Sum.inr k)))) =
      (Measure.infinitePi fun p : {q : ℕ ⊕ ℕ // q ≠ Sum.inl (k + 1) ∧ q ≠ Sum.inr k} =>
          inputLaw p.1).prod innovLaw := by
  let P := {q : ℕ ⊕ ℕ // q ≠ Sum.inl (k + 1) ∧ q ≠ Sum.inr k}
  let e : P ⊕ Bool ≃ ℕ ⊕ ℕ :=
    { toFun := Sum.elim Subtype.val (fun b => if b then Sum.inl (k + 1) else Sum.inr k)
      invFun := fun q =>
        if h1 : q = Sum.inl (k + 1) then Sum.inr true
        else if h2 : q = Sum.inr k then Sum.inr false
        else Sum.inl ⟨q, h1, h2⟩
      left_inv := fun s => by
        rcases s with ⟨q, h1, h2⟩ | (true | false)
        · simp [h1, h2]
        · simp
        · simp
      right_inv := fun q => by
        by_cases h1 : q = Sum.inl (k + 1)
        · subst h1; simp
        · by_cases h2 : q = Sum.inr k
          · subst h2; simp
          · simp [h1, h2] }
  have h1 : limitMeasure.map (fun u s => u (e s)) =
      Measure.infinitePi fun s : P ⊕ Bool => inputLaw (e s) := by
    unfold limitMeasure
    exact Measure.map_infinitePi_infinitePi_of_inj (P := inputLaw) e.injective
  let sumSplit : Bool → Type := fun b => if b then P else Bool
  let e1 : (b : Bool) × sumSplit b ≃ P ⊕ Bool :=
    { toFun := fun s => match s with
        | ⟨true, x⟩ => Sum.inl x
        | ⟨false, y⟩ => Sum.inr y
      invFun := fun s => match s with
        | Sum.inl x => ⟨true, x⟩
        | Sum.inr y => ⟨false, y⟩
      left_inv := fun s => by rcases s with ⟨true | false, _⟩ <;> rfl
      right_inv := fun s => by rcases s with _ | _ <;> rfl }
  have h_e1 : (Measure.infinitePi fun s : P ⊕ Bool => inputLaw (e s)).map (fun f p => f (e1 p)) =
      Measure.infinitePi fun p : (b : Bool) × sumSplit b => inputLaw (e (e1 p)) :=
    Measure.map_infinitePi_infinitePi_of_inj e1.injective
  have h_cur := Measure.infinitePi_map_piCurry
    (μ := fun (b : Bool) (x : sumSplit b) => inputLaw (e (e1 ⟨b, x⟩)))
  have h_ev : (Measure.infinitePi fun b : Bool =>
        Measure.infinitePi fun x : sumSplit b => inputLaw (e (e1 ⟨b, x⟩))).map
      (fun g => (g true, g false)) =
      (Measure.infinitePi fun p : P => inputLaw p.1).prod
        (Measure.infinitePi fun b : Bool => inputLaw (if b then Sum.inl (k + 1) else Sum.inr k)) :=
    Measure.infinitePi_map_eval_prod (i := true) (j := false) (by decide)
  have h_bool : (Measure.infinitePi fun b : Bool =>
        inputLaw (if b then Sum.inl (k + 1) else Sum.inr k)).map
      (fun g : Bool → ℝ => (g true, g false)) = innovLaw :=
    Measure.infinitePi_map_eval_prod (i := true) (j := false) (by decide)
  have hm1 : Measurable (fun f : P ⊕ Bool → ℝ => fun s => f (e1 s)) :=
    Measurable.of_eval fun s => measurable_pi_apply (e1 s)
  have hm2 : Measurable (MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit b) => ℝ)) :=
    (MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit b) => ℝ)).measurable
  have hm3 : Measurable
      (fun g : ∀ b : Bool, sumSplit b → ℝ => ((g true : P → ℝ), (g false : Bool → ℝ))) :=
    (measurable_pi_apply true).prodMk (measurable_pi_apply false)
  have hm4 : Measurable (Prod.map (id : (P → ℝ) → (P → ℝ))
      (fun g : Bool → ℝ => (g true, g false))) :=
    measurable_id.prodMap ((measurable_pi_apply true).prodMk (measurable_pi_apply false))
  have h2 : (Measure.infinitePi fun s : P ⊕ Bool => inputLaw (e s)).map
      (fun f => (fun p : P => f (Sum.inl p), (f (Sum.inr true), f (Sum.inr false)))) =
      (Measure.infinitePi fun p : P => inputLaw p.1).prod innovLaw := by
    have hcomp : (fun f : P ⊕ Bool → ℝ =>
          (fun p : P => f (Sum.inl p), (f (Sum.inr true), f (Sum.inr false)))) =
        (Prod.map id (fun g : Bool → ℝ => (g true, g false))) ∘
        ((fun g : ∀ b : Bool, sumSplit b → ℝ => ((g true : P → ℝ), (g false : Bool → ℝ))) ∘
        ((MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit b) => ℝ)) ∘
          (fun f s => f (e1 s)))) := by
      funext f; rfl
    rw [hcomp, ← Measure.map_map hm4 (hm3.comp (hm2.comp hm1)),
      ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, h_e1, h_cur, h_ev,
      ← Measure.map_prod_map _ _ measurable_id
        ((measurable_pi_apply true).prodMk (measurable_pi_apply false)),
      Measure.map_id, h_bool]
  have hcomp_all : (fun u : (ℕ ⊕ ℕ) → ℝ =>
        (fun p : P => u p.1, (u (Sum.inl (k + 1)), u (Sum.inr k)))) =
      (fun f : P ⊕ Bool → ℝ =>
        (fun p : P => f (Sum.inl p), (f (Sum.inr true), f (Sum.inr false)))) ∘
      (fun u s => u (e s)) := by
    funext u; rfl
  have hm_out : Measurable (fun f : P ⊕ Bool → ℝ =>
      (fun p : P => f (Sum.inl p), (f (Sum.inr true), f (Sum.inr false)))) :=
    (Measurable.of_eval fun p => measurable_pi_apply (Sum.inl p)).prodMk
      ((measurable_pi_apply (Sum.inr true)).prodMk (measurable_pi_apply (Sum.inr false)))
  have hm_in : Measurable (fun (u : (ℕ ⊕ ℕ) → ℝ) s => u (e s)) :=
    Measurable.of_eval fun s => measurable_pi_apply (e s)
  rw [hcomp_all, ← Measure.map_map hm_out hm_in, h1, h2]

private lemma xi_depends_lt {u₁ u₂ : (ℕ ⊕ ℕ) → ℝ} :
    ∀ k, (∀ i ≤ k, u₁ (Sum.inl i) = u₂ (Sum.inl i)) →
      (∀ j < k, u₁ (Sum.inr j) = u₂ (Sum.inr j)) → xi u₁ k = xi u₂ k
  | 0, h1, _ => h1 0 le_rfl
  | k + 1, h1, h2 => by
    simp only [xi]
    rw [xi_depends_lt k (fun i hi => h1 i (by omega)) (fun j hj => h2 j (by omega)),
      h1 (k + 1) le_rfl, h2 k (Nat.lt_succ_self k)]

private lemma limitPair_step_compProd (k : ℕ) :
    limitMeasure.map (fun u => (Preorder.frestrictLe k (fun j => limitPair j u),
        limitPair (k + 1) u)) =
      (limitMeasure.map (fun u => Preorder.frestrictLe k (fun j => limitPair j u))) ⊗ₘ
        markovLiftKernel limitPairKernel k := by
  let P := {q : ℕ ⊕ ℕ // q ≠ Sum.inl (k + 2) ∧ q ≠ Sum.inr (k + 1)}
  let liftU : (P → ℝ) → ((ℕ ⊕ ℕ) → ℝ) := fun w q =>
    if h : q ≠ Sum.inl (k + 2) ∧ q ≠ Sum.inr (k + 1) then w ⟨q, h⟩ else 0
  have hlift_meas : Measurable liftU :=
    Measurable.of_eval fun q => by
      by_cases h : q ≠ Sum.inl (k + 2) ∧ q ≠ Sum.inr (k + 1)
      · have hEq : (fun w : P → ℝ => liftU w q) = fun w => w ⟨q, h⟩ := by
          funext w; simp [liftU, h]
        rw [hEq]; exact measurable_pi_apply _
      · have hEq : (fun w : P → ℝ => liftU w q) = fun _ => 0 := by
          funext w; simp [liftU, h]
        rw [hEq]; exact measurable_const
  let F : (P → ℝ) → ((i : ↥(Finset.Iic k)) → ℝ × ℝ) :=
    fun w => Preorder.frestrictLe k (fun j => limitPair j (liftU w))
  have hF_meas : Measurable F :=
    (Preorder.measurable_frestrictLe k).comp (measurable_limitPair_path.comp hlift_meas)
  have hF_eq : ∀ u : (ℕ ⊕ ℕ) → ℝ,
      F (fun p : P => u p.1) = Preorder.frestrictLe k (fun j => limitPair j u) := by
    intro u; funext ⟨j, hj⟩
    have hjk : j ≤ k := Finset.mem_Iic.mp hj
    apply Prod.ext
    · exact xi_depends_lt (j + 1)
        (fun i hi => by
          have hne : (Sum.inl i : ℕ ⊕ ℕ) ≠ Sum.inl (k + 2) := by intro h; cases h; omega
          simp [liftU, hne])
        (fun r hr => by
          have hne : (Sum.inr r : ℕ ⊕ ℕ) ≠ Sum.inr (k + 1) := by intro h; cases h; omega
          simp [liftU, hne])
    · have hne : (Sum.inr j : ℕ ⊕ ℕ) ≠ Sum.inr (k + 1) := by intro h; cases h; omega
      dsimp only [F, Preorder.frestrictLe]
      simp [limitPair, liftU, hne]
  have hxi_eq : ∀ u : (ℕ ⊕ ℕ) → ℝ,
      xi u (k + 1) = (F (fun p : P => u p.1) ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    intro u; rw [hF_eq u]; rfl
  let split : ((ℕ ⊕ ℕ) → ℝ) → (P → ℝ) × (ℝ × ℝ) := fun u =>
    (fun p => u p.1, (u (Sum.inl (k + 2)), u (Sum.inr (k + 1))))
  have hsplit_meas : Measurable split :=
    (Measurable.of_eval fun p => measurable_pi_apply p.1).prodMk
      ((measurable_pi_apply (Sum.inl (k + 2))).prodMk (measurable_pi_apply (Sum.inr (k + 1))))
  let G : (P → ℝ) × (ℝ × ℝ) → ((i : ↥(Finset.Iic k)) → ℝ × ℝ) × (ℝ × ℝ) := fun p =>
    (F p.1, (((F p.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1 + p.2.1) * p.2.2, p.2.2))
  have hG_meas : Measurable G := by
    have h1 : Measurable (fun p : (P → ℝ) × (ℝ × ℝ) => (F p.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1) :=
      measurable_fst.comp ((measurable_pi_apply ⟨k, Finset.mem_Iic.mpr le_rfl⟩).comp
        (hF_meas.comp measurable_fst))
    have h2 : Measurable (fun p : (P → ℝ) × (ℝ × ℝ) => p.2.1) := measurable_fst.comp measurable_snd
    have h3 : Measurable (fun p : (P → ℝ) × (ℝ × ℝ) => p.2.2) := measurable_snd.comp measurable_snd
    exact (hF_meas.comp measurable_fst).prodMk (((h1.add h2).mul h3).prodMk h3)
  have hcomp : (fun u => (Preorder.frestrictLe k (fun j => limitPair j u),
      limitPair (k + 1) u)) = G ∘ split := by
    funext u
    apply Prod.ext
    · exact (hF_eq u).symm
    · simp only [Function.comp_apply, G, split, limitPair]
      rw [← hxi_eq u]
      rfl
  ext S hS
  rw [hcomp, ← Measure.map_map hG_meas hsplit_meas, limitMeasure_split_at (k + 1),
    Measure.map_apply hG_meas hS, Measure.prod_apply (hS.preimage hG_meas),
    Measure.compProd_apply hS]
  have hfst_map : limitMeasure.map (fun u => Preorder.frestrictLe k (fun j => limitPair j u)) =
      (Measure.infinitePi fun p : P => inputLaw p.1).map F := by
    have h1 : limitMeasure.map (fun (u : (ℕ ⊕ ℕ) → ℝ) (p : P) => u p.1) =
        Measure.infinitePi fun p : P => inputLaw p.1 := by
      have hc : (fun (u : (ℕ ⊕ ℕ) → ℝ) (p : P) => u p.1) = Prod.fst ∘ split := rfl
      rw [hc, ← Measure.map_map measurable_fst hsplit_meas, limitMeasure_split_at (k + 1),
        Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h1, Measure.map_map hF_meas (Measurable.of_eval fun p => measurable_pi_apply p.1)]
    congr 1; funext u; exact (hF_eq u).symm
  rw [hfst_map, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hF_meas]
  congr 1; funext w
  have hslice_meas : MeasurableSet (Prod.mk (F w) ⁻¹' S) :=
    hS.preimage (measurable_prodMk_left (x := F w))
  change innovLaw (Prod.mk w ⁻¹' (G ⁻¹' S)) =
    limitStepKernel (F w ⟨k, Finset.mem_Iic.mpr le_rfl⟩).1 (Prod.mk (F w) ⁻¹' S)
  rw [limitStepKernel_apply _ hslice_meas]
  rfl

private lemma limitPair_hasLaw_pairDensity_and_exp :
    (∀ k : ℕ, HasLaw (fun u => xi u k) (expMeasure 1) limitMeasure) ∧
    (∀ j : ℕ, HasLaw (limitPair j) (volume.withDensity pairDensity) limitMeasure) := by
  have hstep : ∀ k : ℕ, HasLaw (fun u => xi u k) (expMeasure 1) limitMeasure →
      HasLaw (limitPair k) (volume.withDensity pairDensity) limitMeasure ∧
      HasLaw (fun u => xi u (k + 1)) (expMeasure 1) limitMeasure := by
    intro k hk
    let P := {q : ℕ ⊕ ℕ // q ≠ Sum.inl (k + 1) ∧ q ≠ Sum.inr k}
    let liftU : (P → ℝ) → ((ℕ ⊕ ℕ) → ℝ) := fun w q =>
      if h : q ≠ Sum.inl (k + 1) ∧ q ≠ Sum.inr k then w ⟨q, h⟩ else 0
    have hlift_meas : Measurable liftU :=
      Measurable.of_eval fun q => by
        by_cases h : q ≠ Sum.inl (k + 1) ∧ q ≠ Sum.inr k
        · have hEq : (fun w : P → ℝ => liftU w q) = fun w => w ⟨q, h⟩ := by
            funext w; simp [liftU, h]
          rw [hEq]; exact measurable_pi_apply _
        · have hEq : (fun w : P → ℝ => liftU w q) = fun _ => 0 := by
            funext w; simp [liftU, h]
          rw [hEq]; exact measurable_const
    have hxi_lift : ∀ u : (ℕ ⊕ ℕ) → ℝ, xi (liftU (fun p : P => u p.1)) k = xi u k := fun u =>
      xi_depends_lt k
        (fun i hi => by
          have hne : (Sum.inl i : ℕ ⊕ ℕ) ≠ Sum.inl (k + 1) := by intro h; cases h; omega
          simp [liftU, hne])
        (fun j hj => by
          have hne : (Sum.inr j : ℕ ⊕ ℕ) ≠ Sum.inr k := by intro h; cases h; omega
          simp [liftU, hne])
    let split : ((ℕ ⊕ ℕ) → ℝ) → (P → ℝ) × (ℝ × ℝ) := fun u =>
      (fun p => u p.1, (u (Sum.inl (k + 1)), u (Sum.inr k)))
    have hsplit_meas : Measurable split :=
      (Measurable.of_eval fun p => measurable_pi_apply p.1).prodMk
        ((measurable_pi_apply (Sum.inl (k + 1))).prodMk (measurable_pi_apply (Sum.inr k)))
    have htriple : limitMeasure.map (fun u => ((xi u k, u (Sum.inl (k + 1))), u (Sum.inr k))) =
        ((expMeasure 1).prod (expMeasure 1)).prod unif01 := by
      have h1 : limitMeasure.map (fun u => (xi u k, (u (Sum.inl (k + 1)), u (Sum.inr k)))) =
          (expMeasure 1).prod innovLaw := by
        have hcomp : (fun u => (xi u k, (u (Sum.inl (k + 1)), u (Sum.inr k)))) =
            (Prod.map (fun w : P → ℝ => xi (liftU w) k) id) ∘ split := by
          funext u; simp [split, hxi_lift u]
        have hm_xi : Measurable (fun w : P → ℝ => xi (liftU w) k) :=
          (measurable_xi k).comp hlift_meas
        have hxi_law : (Measure.infinitePi fun p : P => inputLaw p.1).map
            (fun w : P → ℝ => xi (liftU w) k) = expMeasure 1 := by
          have hfst : limitMeasure.map (fun (u : (ℕ ⊕ ℕ) → ℝ) (p : P) => u p.1) =
              Measure.infinitePi fun p : P => inputLaw p.1 := by
            have hc : (fun (u : (ℕ ⊕ ℕ) → ℝ) (p : P) => u p.1) = Prod.fst ∘ split := rfl
            rw [hc, ← Measure.map_map measurable_fst hsplit_meas, limitMeasure_split_at k,
              Measure.map_fst_prod, measure_univ, one_smul]
          rw [← hfst, Measure.map_map hm_xi
            (Measurable.of_eval fun p => measurable_pi_apply p.1)]
          simpa only [Function.comp_def, hxi_lift] using hk.map_eq
        rw [hcomp, ← Measure.map_map (hm_xi.prodMap measurable_id) hsplit_meas,
          limitMeasure_split_at k, ← Measure.map_prod_map _ _ hm_xi measurable_id,
          hxi_law, Measure.map_id]
      have hassoc : (fun u : (ℕ ⊕ ℕ) → ℝ => ((xi u k, u (Sum.inl (k + 1))), u (Sum.inr k))) =
          (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm ∘
          (fun u => (xi u k, (u (Sum.inl (k + 1)), u (Sum.inr k)))) := rfl
      rw [hassoc,
        ← Measure.map_map (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm.measurable
        ((measurable_xi k).prodMk ((measurable_pi_apply (Sum.inl (k + 1))).prodMk
          (measurable_pi_apply (Sum.inr k)))), h1]
      exact (MeasureTheory.measurePreserving_prodAssoc
        (expMeasure 1) (expMeasure 1) unif01).symm.map_eq
    have hpair_law : limitMeasure.map (limitPair k) = volume.withDensity pairDensity := by
      have hcomp : limitPair k =
          (fun q : ℝ × ℝ => (q.1 * q.2, q.2)) ∘
          ((Prod.map (fun p : ℝ × ℝ => p.1 + p.2) id) ∘
            (fun u => ((xi u k, u (Sum.inl (k + 1))), u (Sum.inr k)))) := by
        funext u; rfl
      have hm_in : Measurable (fun u : (ℕ ⊕ ℕ) → ℝ =>
          ((xi u k, u (Sum.inl (k + 1))), u (Sum.inr k))) :=
        ((measurable_xi k).prodMk (measurable_pi_apply (Sum.inl (k + 1)))).prodMk
          (measurable_pi_apply (Sum.inr k))
      have hm_add : Measurable (fun p : ℝ × ℝ => p.1 + p.2) :=
        measurable_fst.add measurable_snd
      have hm_mid : Measurable (Prod.map (fun p : ℝ × ℝ => p.1 + p.2) (id : ℝ → ℝ)) :=
        hm_add.prodMap measurable_id
      have hm_out : Measurable (fun q : ℝ × ℝ => (q.1 * q.2, q.2)) :=
        (measurable_fst.mul measurable_snd).prodMk measurable_snd
      rw [hcomp, ← Measure.map_map hm_out (hm_mid.comp hm_in), ← Measure.map_map hm_mid hm_in,
        htriple, ← Measure.map_prod_map _ _ hm_add measurable_id,
        expMeasure_one_add_expMeasure_one, Measure.map_id, gamma2_mul_unif01_eq_pairDensity]
    refine ⟨⟨(measurable_limitPair k).aemeasurable, hpair_law⟩,
      ⟨(measurable_xi (k + 1)).aemeasurable, ?_⟩⟩
    have hc : (fun u => xi u (k + 1)) = Prod.fst ∘ limitPair k := rfl
    rw [hc, ← Measure.map_map measurable_fst (measurable_limitPair k), hpair_law,
      pairDensity_fst_marginal]
  have hxi : ∀ k : ℕ, HasLaw (fun u => xi u k) (expMeasure 1) limitMeasure := by
    intro k
    induction k with
    | zero => exact (measurePreserving_eval_infinitePi inputLaw (Sum.inl 0)).hasLaw
    | succ k ih => exact (hstep k ih).2
  exact ⟨hxi, fun j => (hstep j (hxi j)).1⟩

private lemma limitPair_hasLaw_markovChainMeasure :
    HasLaw (fun u j => limitPair j u)
      (markovChainMeasure limitPairKernel (limitMeasure.map (limitPair 0))) limitMeasure := by
  have hprob0 : IsProbabilityMeasure (limitMeasure.map (limitPair 0)) :=
    ⟨by rw [Measure.map_apply (measurable_limitPair 0) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨measurable_limitPair_path.aemeasurable, ?_⟩
  let μ₁ : Measure (ℕ → ℝ × ℝ) := limitMeasure.map (fun u j => limitPair j u)
  let μ₂ : Measure (ℕ → ℝ × ℝ) :=
    markovChainMeasure limitPairKernel (limitMeasure.map (limitPair 0))
  have hmap_eq : ∀ n : ℕ, μ₁.map (Preorder.frestrictLe n) = μ₂.map (Preorder.frestrictLe n) := by
    intro n
    induction n with
    | zero =>
      let e0 : ((i : ↥(Finset.Iic (0 : ℕ))) → ℝ × ℝ) ≃ᵐ ℝ × ℝ :=
        MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => ℝ × ℝ)
      have h1 : (μ₁.map (Preorder.frestrictLe 0)).map e0 = limitMeasure.map (limitPair 0) := by
        rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0)]
        dsimp only [μ₁]
        rw [Measure.map_map (e0.measurable.comp (Preorder.measurable_frestrictLe 0))
          measurable_limitPair_path]
        rfl
      have h2 : (μ₂.map (Preorder.frestrictLe 0)).map e0 = limitMeasure.map (limitPair 0) := by
        rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0)]
        exact markovChainMeasure_initial_distribution limitPairKernel
          (limitMeasure.map (limitPair 0))
      have h3 := congrArg (Measure.map e0.symm) (h1.trans h2.symm)
      simpa [Measure.map_map e0.symm.measurable e0.measurable] using h3
    | succ n ih =>
      -- Lift `(frestrictLe n, x (n + 1))` to `frestrictLe (n + 1)`
      let combine : ((i : ↥(Finset.Iic n)) → ℝ × ℝ) × (ℝ × ℝ) →
          ((i : ↥(Finset.Iic (n + 1))) → ℝ × ℝ) := fun p i =>
        if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
      have hcomb_meas : Measurable combine :=
        Measurable.of_eval fun i => by
          by_cases h : i.1 ≤ n
          · have hEq : (fun p : ((i : ↥(Finset.Iic n)) → ℝ × ℝ) × (ℝ × ℝ) => combine p i) =
                fun p => p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ := by funext p; simp [combine, h]
            rw [hEq]; exact (measurable_pi_apply _).comp measurable_fst
          · have hEq : (fun p : ((i : ↥(Finset.Iic n)) → ℝ × ℝ) × (ℝ × ℝ) => combine p i) =
                fun p => p.2 := by funext p; simp [combine, h]
            rw [hEq]; exact measurable_snd
      have hcomp_f : Preorder.frestrictLe (π := fun _ : ℕ => ℝ × ℝ) (n + 1) =
          combine ∘ (fun x : ℕ → ℝ × ℝ => (Preorder.frestrictLe n x, x (n + 1))) := by
        funext x ⟨i, hi⟩
        have hi' : i ≤ n + 1 := Finset.mem_Iic.mp hi
        by_cases h : i ≤ n
        · simp [combine, h]
        · have heq : i = n + 1 := by omega
          simp [combine, heq]
      rw [hcomp_f,
        ← Measure.map_map hcomb_meas ((Preorder.measurable_frestrictLe n).prodMk
          (measurable_pi_apply (n + 1))),
        ← Measure.map_map hcomb_meas ((Preorder.measurable_frestrictLe n).prodMk
          (measurable_pi_apply (n + 1)))]
      congr 1
      have hμ1 : μ₁.map (fun x => (Preorder.frestrictLe n x, x (n + 1))) =
          μ₁.map (Preorder.frestrictLe n) ⊗ₘ markovLiftKernel limitPairKernel n := by
        dsimp only [μ₁]
        rw [Measure.map_map ((Preorder.measurable_frestrictLe n).prodMk
            (measurable_pi_apply (n + 1))) measurable_limitPair_path,
          Measure.map_map (Preorder.measurable_frestrictLe n) measurable_limitPair_path]
        exact limitPair_step_compProd n
      have hμ2 : μ₂.map (fun x => (Preorder.frestrictLe n x, x (n + 1))) =
          μ₂.map (Preorder.frestrictLe n) ⊗ₘ markovLiftKernel limitPairKernel n :=
        (@Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (fun _ : ℕ => ℝ × ℝ) _ (markovLiftKernel limitPairKernel) _
          (limitMeasure.map (limitPair 0)) hprob0 n).symm
      rw [hμ1, hμ2, ih]
  have hpi : IsProjectiveLimit μ₁ (fun I : Finset ℕ => μ₁.map I.restrict) := fun _ => rfl
  have hpi2 : IsProjectiveLimit μ₂ (fun I : Finset ℕ => μ₁.map I.restrict) := by
    intro I
    let n := I.sup id
    have hI : I ⊆ Finset.Iic n := fun k hk => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hk)
    let proj : ((i : ↥(Finset.Iic n)) → ℝ × ℝ) → ((i : I) → ℝ × ℝ) :=
      fun f i => f ⟨i.1, hI i.2⟩
    have hproj : Measurable proj := Measurable.of_eval fun i => measurable_pi_apply _
    have hcomp : I.restrict (π := fun _ : ℕ => ℝ × ℝ) =
        proj ∘ Preorder.frestrictLe (π := fun _ : ℕ => ℝ × ℝ) n := by
      funext p; rfl
    dsimp only
    rw [hcomp, ← Measure.map_map hproj (Preorder.measurable_frestrictLe n),
      ← Measure.map_map hproj (Preorder.measurable_frestrictLe n), hmap_eq n]
  exact hpi.unique hpi2

private lemma limitPair_shift_identDistrib (d : ℕ) :
    IdentDistrib (fun u j => limitPair (d + j) u) (fun u j => limitPair j u)
      limitMeasure limitMeasure := by
  have hmeas_shift : Measurable (fun (u : (ℕ ⊕ ℕ) → ℝ) (j : ℕ) => limitPair (d + j) u) :=
    Measurable.of_eval fun j => measurable_limitPair (d + j)
  refine ⟨hmeas_shift.aemeasurable, measurable_limitPair_path.aemeasurable, ?_⟩
  -- Both sides equal `markovChainMeasure limitPairKernel (volume.withDensity pairDensity)`!
  have hstat0 : limitMeasure.map (limitPair 0) = volume.withDensity pairDensity :=
    (limitPair_hasLaw_pairDensity_and_exp.2 0).map_eq
  have hstatd : limitMeasure.map (limitPair d) = volume.withDensity pairDensity :=
    (limitPair_hasLaw_pairDensity_and_exp.2 d).map_eq
  rw [limitPair_hasLaw_markovChainMeasure.map_eq, hstat0]
  have hprob_pd : IsProbabilityMeasure (volume.withDensity pairDensity) :=
    hstat0 ▸ ⟨by rw [Measure.map_apply (measurable_limitPair 0) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let μ₁ : Measure (ℕ → ℝ × ℝ) := limitMeasure.map (fun u j => limitPair (d + j) u)
  let μ₂ : Measure (ℕ → ℝ × ℝ) :=
    markovChainMeasure limitPairKernel (volume.withDensity pairDensity)
  have hmap_eq : ∀ n : ℕ, μ₁.map (Preorder.frestrictLe n) = μ₂.map (Preorder.frestrictLe n) := by
    intro n
    induction n with
    | zero =>
      let e0 : ((i : ↥(Finset.Iic (0 : ℕ))) → ℝ × ℝ) ≃ᵐ ℝ × ℝ :=
        MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => ℝ × ℝ)
      have h1 : (μ₁.map (Preorder.frestrictLe 0)).map e0 = volume.withDensity pairDensity := by
        rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0)]
        dsimp only [μ₁]
        rw [Measure.map_map (e0.measurable.comp (Preorder.measurable_frestrictLe 0)) hmeas_shift]
        have hfun : (e0 ∘ Preorder.frestrictLe 0) ∘ (fun u j => limitPair (d + j) u) =
            limitPair d := by
          funext u
          have hdef : (default : ↥(Finset.Iic (0 : ℕ))).1 = 0 :=
            Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp (default : ↥(Finset.Iic (0 : ℕ))).2)
          change limitPair (d + (default : ↥(Finset.Iic (0 : ℕ))).1) u = limitPair d u
          rw [hdef, add_zero]
        rw [hfun]; exact hstatd
      have h2 : (μ₂.map (Preorder.frestrictLe 0)).map e0 = volume.withDensity pairDensity := by
        rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0)]
        exact markovChainMeasure_initial_distribution limitPairKernel
          (volume.withDensity pairDensity)
      have h3 := congrArg (Measure.map e0.symm) (h1.trans h2.symm)
      simpa [Measure.map_map e0.symm.measurable e0.measurable] using h3
    | succ n ih =>
      let combine : ((i : ↥(Finset.Iic n)) → ℝ × ℝ) × (ℝ × ℝ) →
          ((i : ↥(Finset.Iic (n + 1))) → ℝ × ℝ) := fun p i =>
        if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
      have hcomb_meas : Measurable combine :=
        Measurable.of_eval fun i => by
          by_cases h : i.1 ≤ n
          · have hEq : (fun p : ((i : ↥(Finset.Iic n)) → ℝ × ℝ) × (ℝ × ℝ) => combine p i) =
                fun p => p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ := by funext p; simp [combine, h]
            rw [hEq]; exact (measurable_pi_apply _).comp measurable_fst
          · have hEq : (fun p : ((i : ↥(Finset.Iic n)) → ℝ × ℝ) × (ℝ × ℝ) => combine p i) =
                fun p => p.2 := by funext p; simp [combine, h]
            rw [hEq]; exact measurable_snd
      have hcomp_f : Preorder.frestrictLe (π := fun _ : ℕ => ℝ × ℝ) (n + 1) =
          combine ∘ (fun x : ℕ → ℝ × ℝ => (Preorder.frestrictLe n x, x (n + 1))) := by
        funext x ⟨i, hi⟩
        have hi' : i ≤ n + 1 := Finset.mem_Iic.mp hi
        by_cases h : i ≤ n
        · simp [combine, h]
        · have heq : i = n + 1 := by omega
          simp [combine, heq]
      rw [hcomp_f,
        ← Measure.map_map hcomb_meas ((Preorder.measurable_frestrictLe n).prodMk
          (measurable_pi_apply (n + 1))),
        ← Measure.map_map hcomb_meas ((Preorder.measurable_frestrictLe n).prodMk
          (measurable_pi_apply (n + 1)))]
      congr 1
      -- Show `μ₁` satisfies the same `compProd` via `limitPair_step_compProd (d + n)`
      have hμ1 : μ₁.map (fun x => (Preorder.frestrictLe n x, x (n + 1))) =
          μ₁.map (Preorder.frestrictLe n) ⊗ₘ markovLiftKernel limitPairKernel n := by
        let shiftHist : ((i : ↥(Finset.Iic (d + n))) → ℝ × ℝ) →
            ((i : ↥(Finset.Iic n)) → ℝ × ℝ) := fun f i =>
          f ⟨d + i.1, Finset.mem_Iic.mpr (Nat.add_le_add_left (Finset.mem_Iic.mp i.2) d)⟩
        have hsh_meas : Measurable shiftHist :=
          Measurable.of_eval fun i => measurable_pi_apply _
        have hcomp_pair : (fun u : (ℕ ⊕ ℕ) → ℝ =>
              (Preorder.frestrictLe n (fun j => limitPair (d + j) u),
                limitPair (d + (n + 1)) u)) =
            (Prod.map shiftHist id) ∘
            (fun u => (Preorder.frestrictLe (d + n) (fun j => limitPair j u),
              limitPair (d + n + 1) u)) := by
          funext u; rfl
        dsimp only [μ₁]
        rw [Measure.map_map ((Preorder.measurable_frestrictLe n).prodMk
            (measurable_pi_apply (n + 1))) hmeas_shift,
          Measure.map_map (Preorder.measurable_frestrictLe n) hmeas_shift]
        change limitMeasure.map (fun u =>
            (Preorder.frestrictLe n (fun j => limitPair (d + j) u),
              limitPair (d + (n + 1)) u)) = _
        have hm_hist : Measurable (fun u : (ℕ ⊕ ℕ) → ℝ =>
            (Preorder.frestrictLe (d + n) (fun j => limitPair j u),
              limitPair (d + n + 1) u)) :=
          ((Preorder.measurable_frestrictLe (d + n)).comp measurable_limitPair_path).prodMk
            (measurable_limitPair (d + n + 1))
        rw [hcomp_pair, ← Measure.map_map (hsh_meas.prodMap measurable_id) hm_hist,
          limitPair_step_compProd (d + n)]
        ext S hS
        rw [Measure.map_apply (hsh_meas.prodMap measurable_id) hS,
          Measure.compProd_apply (hS.preimage (hsh_meas.prodMap measurable_id)),
          Measure.compProd_apply hS]
        have hm_dn : Measurable (fun u : (ℕ ⊕ ℕ) → ℝ =>
            Preorder.frestrictLe (d + n) (fun j => limitPair j u)) :=
          (Preorder.measurable_frestrictLe (d + n)).comp measurable_limitPair_path
        have hfst_sh : limitMeasure.map
              (Preorder.frestrictLe n ∘ fun u j => limitPair (d + j) u) =
            (limitMeasure.map (fun u => Preorder.frestrictLe (d + n) (fun j => limitPair j u))).map
              shiftHist := by
          rw [Measure.map_map hsh_meas hm_dn]
          rfl
        rw [hfst_sh, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hsh_meas]
        rfl
      have hμ2 : μ₂.map (fun x => (Preorder.frestrictLe n x, x (n + 1))) =
          μ₂.map (Preorder.frestrictLe n) ⊗ₘ markovLiftKernel limitPairKernel n :=
        (@Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (fun _ : ℕ => ℝ × ℝ) _ (markovLiftKernel limitPairKernel) _
          (volume.withDensity pairDensity) hprob_pd n).symm
      rw [hμ1, hμ2, ih]
  have hpi : IsProjectiveLimit μ₁ (fun I : Finset ℕ => μ₁.map I.restrict) := fun _ => rfl
  have hpi2 : IsProjectiveLimit μ₂ (fun I : Finset ℕ => μ₁.map I.restrict) := by
    intro I
    let n := I.sup id
    have hI : I ⊆ Finset.Iic n := fun k hk => Finset.mem_Iic.mpr (Finset.le_sup (f := id) hk)
    let proj : ((i : ↥(Finset.Iic n)) → ℝ × ℝ) → ((i : I) → ℝ × ℝ) :=
      fun f i => f ⟨i.1, hI i.2⟩
    have hproj : Measurable proj := Measurable.of_eval fun i => measurable_pi_apply _
    have hcomp : I.restrict (π := fun _ : ℕ => ℝ × ℝ) =
        proj ∘ Preorder.frestrictLe (π := fun _ : ℕ => ℝ × ℝ) n := by
      funext p; rfl
    dsimp only
    rw [hcomp, ← Measure.map_map hproj (Preorder.measurable_frestrictLe n),
      ← Measure.map_map hproj (Preorder.measurable_frestrictLe n), hmap_eq n]
  exact hpi.unique hpi2

/-! ### Section 5B: Uniform tightness, quantile coupling, and `record_scaling_limit` -/

/-! #### Deterministic growth and uniform $L^1$ tightness of $R_j^2 / A_j$ -/

private lemma record_ae_valid : ∀ᵐ ω ∂treeMeasure,
    (∀ i : ℕ, 1 ≤ (record i ω).1 ∧ (record i ω).1 < (record i ω).2 ∧
      (record i ω).2 < (record (i + 1) ω).2) ∧
    (∀ i : ℕ, i + 2 ≤ (record i ω).2) := by
  filter_upwards [record_chain_law.1] with ω ⟨h0, hstep⟩
  have h1 : ∀ i : ℕ, 1 ≤ (record i ω).1 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => have := (hstep i).2.1; omega
  have h2 : ∀ i : ℕ, i + 2 ≤ (record i ω).2 := by
    intro i
    induction i with
    | zero => have := (hstep 0).1; omega
    | succ i ih => have := (hstep i).2.2.2; omega
  exact ⟨fun i => ⟨h1 i, (hstep i).1, (hstep i).2.2.2⟩, h2⟩

private lemma rankTail_step_mul {r a x : ℕ} (hr : 1 ≤ r) (hra : r < a)
    (hx1 : 1 ≤ x) (hx2 : x ≤ a - r) :
    rankTail r a (x + 1) =
      rankTail r a x * (1 - 2 * ((r + x : ℕ) : ℝ) / ((a : ℝ) + ((r + x : ℕ) : ℝ))) := by
  have hsub := rankTail_sub_succ (r := r) (a := a) (r' := r + x) hr (by omega) (by omega)
  have heq : r + x - r = x := by omega
  rw [heq] at hsub
  linarith

private lemma rankTail_antitone {r a : ℕ} (hr : 1 ≤ r) (hra : r < a) :
    Antitone (rankTail r a) := by
  refine antitone_nat_of_succ_le fun x => ?_
  by_cases hx0 : x = 0
  · subst hx0; rw [rankTail_one hra]; simp [rankTail]
  · by_cases hx2 : x ≤ a - r
    · rw [rankTail_step_mul hr hra (by omega) hx2]
      have hnn := rankTail_nonneg r a x
      have hpos : 0 ≤ 2 * ((r + x : ℕ) : ℝ) / ((a : ℝ) + ((r + x : ℕ) : ℝ)) := by positivity
      nlinarith
    · have hgt1 : a - r < x := by omega
      have hgt2 : a - r < x + 1 := by omega
      simp [rankTail, hgt1, hgt2, hx0]

private lemma rankTail_le_one {r a : ℕ} (hr : 1 ≤ r) (hra : r < a) (x : ℕ) :
    rankTail r a x ≤ 1 := by
  calc rankTail r a x ≤ rankTail r a 0 := rankTail_antitone hr hra (Nat.zero_le x)
    _ = 1 := by simp [rankTail]

private lemma rankTail_le_exp_half {r a x : ℕ} (hr : 1 ≤ r) (hra : r < a)
    (hx1 : 1 ≤ x) (hx2 : x ≤ a - r) :
    rankTail r a x ≤
      Real.exp (-((((r + x - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ)))) := by
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, add_tsub_cancel_right, sub_self, zero_div, neg_zero, Real.exp_zero]
      rw [rankTail_one hra]
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ a - r := by omega
      rw [rankTail_step_mul hr hra hk1 hk2]
      have hfactor : 1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ)) ≤
          Real.exp (-(((r + k : ℕ) : ℝ) / (a : ℝ))) := by
        have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
        have hrk_lt : ((r + k : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show r + k ≤ a by omega)
        have hden : (a : ℝ) + ((r + k : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by linarith
        have hden_pos : (0 : ℝ) < (a : ℝ) + ((r + k : ℕ) : ℝ) := by positivity
        have hdiv : ((r + k : ℕ) : ℝ) / (a : ℝ) ≤
            2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ)) := by
          rw [div_le_div_iff₀ ha_pos hden_pos]
          nlinarith [show (0 : ℝ) ≤ ((r + k : ℕ) : ℝ) by positivity]
        calc 1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ))
            ≤ 1 - ((r + k : ℕ) : ℝ) / (a : ℝ) := by linarith
          _ ≤ Real.exp (-(((r + k : ℕ) : ℝ) / (a : ℝ))) := by
            linarith [Real.add_one_le_exp (-(((r + k : ℕ) : ℝ) / (a : ℝ)))]
      have hfactor_nn : 0 ≤ 1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ)) := by
        have hden_pos : (0 : ℝ) < (a : ℝ) + ((r + k : ℕ) : ℝ) := by positivity
        rw [sub_nonneg, div_le_one hden_pos]
        exact_mod_cast (show 2 * (r + k) ≤ a + (r + k) by omega)
      calc rankTail r a k * (1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ)))
          ≤ Real.exp (-((((r + k - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ)))) *
              Real.exp (-(((r + k : ℕ) : ℝ) / (a : ℝ))) :=
            mul_le_mul (ih hk1 hk2) hfactor hfactor_nn (Real.exp_nonneg _)
        _ = Real.exp (-((((r + k - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ))) +
              (-(((r + k : ℕ) : ℝ) / (a : ℝ)))) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-((((r + (k + 1) - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ)))) := by
            apply Real.exp_le_exp.mpr
            have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
            have hc1 : ((r + k - 1 : ℕ) : ℝ) = (r : ℝ) + k - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hc2 : ((r + (k + 1) - 1 : ℕ) : ℝ) = (r : ℝ) + k := by
              rw [show r + (k + 1) - 1 = r + k by omega]; push_cast; ring
            rw [hc1, hc2]
            have hnum : ((r : ℝ) + k) ^ 2 - (r : ℝ) ^ 2 ≤
                ((r : ℝ) + k - 1) ^ 2 - (r : ℝ) ^ 2 + 2 * ((r : ℝ) + k) := by nlinarith
            have hdiv : (((r : ℝ) + k) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ)) ≤
                (((r : ℝ) + k - 1) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ)) +
                  ((r + k : ℕ) : ℝ) / (a : ℝ) := by
              push_cast
              rw [show ((r : ℝ) + k) / (a : ℝ) = 2 * ((r : ℝ) + k) / (2 * (a : ℝ)) by
                field_simp [ha_pos.ne'], ← add_div]
              exact div_le_div_of_nonneg_right hnum (by positivity)
            linarith

private lemma tsum_inv_triple_consecutive (c : ℕ) (hc : 1 ≤ c) :
    HasSum (fun k : ℕ =>
      1 / ((((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ)) * ((c + k + 2 : ℕ) : ℝ)))
      (1 / (2 * (c : ℝ) * ((c + 1 : ℕ) : ℝ))) := by
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N,
        (1 / ((((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ)) * ((c + k + 2 : ℕ) : ℝ))) =
        1 / (2 * (c : ℝ) * ((c + 1 : ℕ) : ℝ)) -
          1 / (2 * ((c + N : ℕ) : ℝ) * ((c + N + 1 : ℕ) : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (c : ℝ) ≠ 0 := by positivity
      have h2 : (c + 1 : ℝ) ≠ 0 := by positivity
      have h3 : (c + N : ℝ) ≠ 0 := by positivity
      have h4 : (c + N + 1 : ℝ) ≠ 0 := by positivity
      have h5 : (c + N + 2 : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2, h3, h4, h5]
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  simp_rw [hpart]
  have ht0 : Tendsto (fun N : ℕ =>
      (1 : ℝ) / (2 * ((c + N : ℕ) : ℝ) * ((c + N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have h1 : Tendsto (fun N : ℕ => (2 : ℝ) * ((c + N : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((Filter.tendsto_atTop_add_const_left atTop (c : ℝ) tendsto_natCast_atTop_atTop).congr
          fun N => by push_cast; rfl)
    have h2 : Tendsto (fun N : ℕ => ((c + N + 1 : ℕ) : ℝ)) atTop atTop :=
      (Filter.tendsto_atTop_add_const_left atTop ((c + 1 : ℕ) : ℝ)
        tendsto_natCast_atTop_atTop).congr fun N => by push_cast; ring
    exact h1.atTop_mul_atTop₀ h2
  simpa using tendsto_const_nhds.sub ht0

private lemma arrival_ratio_tsum_le {a r' : ℕ} (ha : 2 ≤ a) (hr' : 2 ≤ r') :
    ∑' y : ℕ, (if 1 ≤ y then
        ((a : ℝ) / ((a + y : ℕ) : ℝ)) *
          ((a + (r' : ℝ)) / (((a + (r' : ℝ) + y - 1) * (a + (r' : ℝ) + y))))
      else 0) ≤ 7 / 10 := by
  let c : ℕ := a + r'
  have hc4 : 4 ≤ c := by simp only [c]; omega
  have hshift : (∑' y : ℕ, if 1 ≤ y then
      ((a : ℝ) / ((a + y : ℕ) : ℝ)) *
        ((a + (r' : ℝ)) / (((a + (r' : ℝ) + y - 1) * (a + (r' : ℝ) + y)))) else 0) =
      ∑' k : ℕ, ((a : ℝ) / ((a + (k + 1) : ℕ) : ℝ)) *
        ((c : ℝ) / ((((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ)))) := by
    rw [← tsum_subtype_eq_of_support_subset (s := Ici 1) (by
      intro y hy; simp only [Function.mem_support, ne_eq] at hy
      by_contra hnot; exact hy (ite_eq_right_iff.mpr fun h => absurd h hnot))]
    let e : ℕ ≃ Ici (1 : ℕ) :=
      { toFun := fun k => ⟨k + 1, show 1 ≤ k + 1 by omega⟩
        invFun := fun y => y.1 - 1
        left_inv := fun k => by dsimp only; omega
        right_inv := fun y => Subtype.ext (by
          dsimp only; have := y.2; simp only [mem_Ici] at this; omega) }
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun k => ?_
    have hge : 1 ≤ k + 1 := by omega
    simp only [e, Equiv.coe_fn_mk, hge, ↓reduceIte]
    congr 1
    have hc_eq : (a : ℝ) + (r' : ℝ) = (c : ℝ) := by simp [c]
    rw [hc_eq]
    congr 1
    push_cast; ring
  rw [hshift]
  let f : ℕ → ℝ := fun k =>
    ((a : ℝ) / ((a + (k + 1) : ℕ) : ℝ)) *
      ((c : ℝ) / ((((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ))))
  let g : ℕ → ℝ := fun k =>
    if k = 0 then (c : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2)
    else ((c : ℝ) ^ 2) *
      (1 / ((((c + (k - 1) : ℕ) : ℝ) * ((c + (k - 1) + 1 : ℕ) : ℝ)) *
        ((c + (k - 1) + 2 : ℕ) : ℝ)))
  have hfg : ∀ k : ℕ, f k ≤ g k := by
    intro k
    have hfrac : (a : ℝ) / ((a + (k + 1) : ℕ) : ℝ) ≤ (c : ℝ) / ((c + k + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show a ≤ c by simp only [c]; omega)
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
    by_cases hk : k = 0
    · subst hk
      simp only [f, g, ↓reduceIte, Nat.add_zero]
      have h1 : (a : ℝ) / ((a + 1 : ℕ) : ℝ) ≤ (c : ℝ) / ((c + 1 : ℕ) : ℝ) := hfrac
      have h2 : (c : ℝ) / ((c : ℝ) * ((c + 1 : ℕ) : ℝ)) = 1 / ((c + 1 : ℕ) : ℝ) := by
        have hc0 : (c : ℝ) ≠ 0 := by positivity
        field_simp [hc0]
      rw [h2]
      calc (a : ℝ) / ((a + 1 : ℕ) : ℝ) * (1 / ((c + 1 : ℕ) : ℝ))
          ≤ (c : ℝ) / ((c + 1 : ℕ) : ℝ) * (1 / ((c + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (c : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2 := by ring
    · simp only [f, g, hk, ↓reduceIte]
      have hcm : ((c + (k - 1) : ℕ) : ℝ) ≤ ((c + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show c + (k - 1) ≤ c + k + 1 by omega)
      have h1 : c + (k - 1) + 1 = c + k := by omega
      have h2 : c + (k - 1) + 2 = c + k + 1 := by omega
      rw [h1, h2]
      calc (a : ℝ) / ((a + (k + 1) : ℕ) : ℝ) *
            ((c : ℝ) / (((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ)))
          ≤ (c : ℝ) / ((c + k + 1 : ℕ) : ℝ) *
              ((c : ℝ) / (((c + k : ℕ) : ℝ) * ((c + k + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = (c : ℝ) ^ 2 * (1 / ((((c + k + 1 : ℕ) : ℝ) * ((c + k : ℕ) : ℝ)) *
              ((c + k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ (c : ℝ) ^ 2 * (1 / ((((c + (k - 1) : ℕ) : ℝ) * ((c + k : ℕ) : ℝ)) *
              ((c + k + 1 : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcm (by positivity)) (by positivity)
  have hg_sum : HasSum g ((c : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2) +
      (c : ℝ) ^ 2 * (1 / (2 * (c : ℝ) * ((c + 1 : ℕ) : ℝ)))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, g, ↓reduceIte, add_sub_cancel_left]
    have htail :=
      (tsum_inv_triple_consecutive c (le_trans (by norm_num) hc4)).mul_left ((c : ℝ) ^ 2)
    refine htail.congr_fun fun k => ?_
    simp
  have hf_summable : Summable f :=
    Summable.of_nonneg_of_le (fun k => by positivity) hfg hg_sum.summable
  calc ∑' k : ℕ, f k ≤ ∑' k : ℕ, g k := hf_summable.tsum_le_tsum hfg hg_sum.summable
    _ = (c : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2) +
          (c : ℝ) ^ 2 * (1 / (2 * (c : ℝ) * ((c + 1 : ℕ) : ℝ))) := hg_sum.tsum_eq
    _ ≤ 7 / 10 := by
        have hc_ge : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc4
        have hc1_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
        have h1 : (c : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 5 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
        have h2 : (c : ℝ) ^ 2 * (1 / (2 * (c : ℝ) * ((c + 1 : ℕ) : ℝ))) ≤ 1 / 2 := by
          have hc0 : (c : ℝ) ≠ 0 := by positivity
          have heq : (c : ℝ) ^ 2 * (1 / (2 * (c : ℝ) * ((c + 1 : ℕ) : ℝ))) =
              (c : ℝ) / (2 * ((c + 1 : ℕ) : ℝ)) := by field_simp [hc0]
          rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; linarith
        linarith

private lemma recordKernel_expect_rSq_div_a {r a : ℕ} (hr : 1 ≤ r) (hra : r < a) :
    ∫ z', ((z'.1 : ℝ) ^ 2 / (a : ℝ)) ∂(recordKernel (r, a)) ≤ (r : ℝ) ^ 2 / (a : ℝ) + 8 := by
  have hprob : IsProbabilityMeasure (recordKernel (r, a)) := inferInstance
  -- Express integral over `recordKernel (r, a)` as a finite sum over `r' ∈ Icc (r + 1) a`.
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hmeas_int : ∫ z', ((z'.1 : ℝ) ^ 2 / (a : ℝ)) ∂(recordKernel (r, a)) =
      ∑ r' ∈ Finset.Icc (r + 1) a,
        ((r' : ℝ) ^ 2 / (a : ℝ)) * (recordKernel (r, a)).real {z | z.1 = r'} := by
    have hsupp : ∀ᵐ z' ∂(recordKernel (r, a)), z'.1 ∈ Finset.Icc (r + 1) a := by
      rw [ae_iff]
      have hsub : {z' : ℕ × ℕ | ¬ z'.1 ∈ Finset.Icc (r + 1) a} ⊆
          {z' | z'.1 ≤ r} ∪ {z' | a + 1 ≤ z'.1} := by
        intro z' hz'
        simp only [Finset.mem_Icc, not_and_or, not_le, mem_union, mem_ofPred_eq] at hz' ⊢
        rcases hz' with h | h
        · left; omega
        · right; omega
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [recordKernel_apply_set hr hra]
        refine tsum_eq_zero_iff.mpr fun w => ?_
        by_cases hw : w.1 ≤ r
        · simp [recordStepPMF, hw, not_lt.mpr hw]
        · simp [hw]
      · have hgt : a - r < a - r + 1 := by omega
        have heq : {z' : ℕ × ℕ | a + 1 ≤ z'.1} = {z' | r + (a - r + 1) ≤ z'.1} := by
          ext z'; simp only [mem_ofPred_eq]; omega
        rw [heq, recordKernel_tail_ge hr hra]
        simp [rankTail, hgt]
    have hsum_fn : ∀ᵐ z' ∂(recordKernel (r, a)),
        ((z'.1 : ℝ) ^ 2 / (a : ℝ)) =
          ∑ r' ∈ Finset.Icc (r + 1) a,
            ({z : ℕ × ℕ | z.1 = r'}).indicator (fun _ => ((r' : ℝ) ^ 2 / (a : ℝ))) z' := by
      filter_upwards [hsupp] with z' hz'
      rw [Finset.sum_eq_single z'.1]
      · simp
      · intro r' _ hne; simp [Set.indicator, hne.symm]
      · intro hnot; exact absurd hz' hnot
    rw [integral_congr_ae hsum_fn, integral_finsetSum]
    · refine Finset.sum_congr rfl fun r' _ => ?_
      rw [integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul, mul_comm]
    · intro r' _
      exact (integrable_const _).indicator (MeasurableSet.of_discrete)
  rw [hmeas_int]
  -- Rewrite `(recordKernel (r, a)).real {z | z.1 = r'}` as a `rankTail` difference
  have hpmf : ∀ r' ∈ Finset.Icc (r + 1) a,
      (recordKernel (r, a)).real {z | z.1 = r'} =
        rankTail r a (r' - r) - rankTail r a (r' - r + 1) := by
    intro r' hr'
    simp only [Finset.mem_Icc] at hr'
    have hEq := recordKernel_fst_eq hr hra (by omega : r < r') hr'.2
    rw [Measure.real, hEq, ENNReal.toReal_ofReal (sub_nonneg.mpr
      (rankTail_antitone hr hra (Nat.le_succ _)))]
  -- Abel summation (summation by parts) for `∑_{x=1}^{a-r} ((r+x)^2 / a) * (T(x) - T(x+1))`
  let d := a - r
  have hd : 1 ≤ d := by omega
  have hab : ∑ r' ∈ Finset.Icc (r + 1) a,
      ((r' : ℝ) ^ 2 / (a : ℝ)) * (recordKernel (r, a)).real {z | z.1 = r'} =
      (r : ℝ) ^ 2 / (a : ℝ) +
        ∑ x ∈ Finset.Icc 1 d,
          ((((r + x : ℕ) : ℝ) ^ 2 - ((r + x - 1 : ℕ) : ℝ) ^ 2) / (a : ℝ)) * rankTail r a x := by
    have hreidx : ∑ r' ∈ Finset.Icc (r + 1) a,
        ((r' : ℝ) ^ 2 / (a : ℝ)) * (recordKernel (r, a)).real {z | z.1 = r'} =
        ∑ x ∈ Finset.Icc 1 d,
          (((r + x : ℕ) : ℝ) ^ 2 / (a : ℝ)) * (rankTail r a x - rankTail r a (x + 1)) := by
      refine Finset.sum_bij (fun r' _ => r' - r) ?_ ?_ ?_ ?_
      · intro r' hr'; simp only [Finset.mem_Icc] at hr' ⊢; omega
      · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
      · intro x hx; simp only [Finset.mem_Icc] at hx
        exact ⟨r + x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r' hr'
        rw [hpmf r' hr']
        simp only [Finset.mem_Icc] at hr'
        have : r + (r' - r) = r' := by omega
        rw [this]
    rw [hreidx]
    -- Induction on `d` for telescoping identity (with `rankTail r a (d + 1) = 0`)
    have hgen : ∀ n : ℕ, 1 ≤ n →
        ∑ x ∈ Finset.Icc 1 n,
          (((r + x : ℕ) : ℝ) ^ 2 / (a : ℝ)) * (rankTail r a x - rankTail r a (x + 1)) =
        ((r : ℝ) ^ 2 / (a : ℝ)) * rankTail r a 1 -
          (((r + n : ℕ) : ℝ) ^ 2 / (a : ℝ)) * rankTail r a (n + 1) +
        ∑ x ∈ Finset.Icc 1 n,
          ((((r + x : ℕ) : ℝ) ^ 2 - ((r + x - 1 : ℕ) : ℝ) ^ 2) / (a : ℝ)) * rankTail r a x := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp; ring
        · have hk1 : 1 ≤ k := by omega
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
          rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih hk1]
          have hsub : r + (k + 1) - 1 = r + k := by omega
          rw [hsub]; ring
    have hlast : rankTail r a (d + 1) = 0 := by
      have : a - r < d + 1 := by omega
      simp [rankTail, this]
    rw [hgen d hd, rankTail_one hra, hlast]; ring
  rw [hab]
  suffices hsum_le : ∑ x ∈ Finset.Icc 1 d,
      ((((r + x : ℕ) : ℝ) ^ 2 - ((r + x - 1 : ℕ) : ℝ) ^ 2) / (a : ℝ)) * rankTail r a x ≤ 8 by
    linarith
  -- Bound each term by `2 * exp 1 * (exp (-u (x - 1)) - exp (-u x))`
  let u : ℕ → ℝ := fun k => (((r + k : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ))
  have hterm : ∀ x ∈ Finset.Icc 1 d,
      ((((r + x : ℕ) : ℝ) ^ 2 - ((r + x - 1 : ℕ) : ℝ) ^ 2) / (a : ℝ)) * rankTail r a x ≤
        2 * Real.exp 1 * (Real.exp (-u (x - 1)) - Real.exp (-u x)) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    have hdu : u x - u (x - 1) =
        (((r + x : ℕ) : ℝ) ^ 2 - ((r + x - 1 : ℕ) : ℝ) ^ 2) / (2 * (a : ℝ)) := by
      simp only [u, show r + (x - 1) = r + x - 1 by omega]; ring
    have hdu_nn : 0 ≤ u x - u (x - 1) := by
      rw [hdu]
      have : ((r + x - 1 : ℕ) : ℝ) ≤ ((r + x : ℕ) : ℝ) := by
        exact_mod_cast (show r + x - 1 ≤ r + x by omega)
      have : ((r + x - 1 : ℕ) : ℝ) ^ 2 ≤ ((r + x : ℕ) : ℝ) ^ 2 := by nlinarith
      exact div_nonneg (by linarith) (by positivity)
    have hdu_le1 : u x - u (x - 1) ≤ 1 := by
      rw [hdu, div_le_one (by positivity)]
      have hc : ((r + x - 1 : ℕ) : ℝ) = ((r + x : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have hrx : ((r + x : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show r + x ≤ a by omega)
      nlinarith
    -- `t * exp (-u (x - 1)) ≤ exp 1 * (exp (-u (x - 1)) - exp (-u x))` for `t ∈ [0, 1]`
    have hexp_diff : (u x - u (x - 1)) * Real.exp (-u (x - 1)) ≤
        Real.exp 1 * (Real.exp (-u (x - 1)) - Real.exp (-u x)) := by
      have h1 : (u x - u (x - 1)) ≤ Real.exp (u x - u (x - 1)) - 1 := by
        linarith [Real.add_one_le_exp (u x - u (x - 1))]
      have h2 : Real.exp (u x - u (x - 1)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hdu_le1
      have h3 : (u x - u (x - 1)) * Real.exp (-u x) ≤
          Real.exp (-u (x - 1)) - Real.exp (-u x) := by
        calc (u x - u (x - 1)) * Real.exp (-u x)
            ≤ (Real.exp (u x - u (x - 1)) - 1) * Real.exp (-u x) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
          _ = Real.exp (u x - u (x - 1)) * Real.exp (-u x) - Real.exp (-u x) := by ring
          _ = Real.exp (-u (x - 1)) - Real.exp (-u x) := by
              rw [← Real.exp_add]; congr 2; ring
      have h4 : Real.exp (-u (x - 1)) = Real.exp (u x - u (x - 1)) * Real.exp (-u x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (u x - u (x - 1)) * Real.exp (-u (x - 1))
          = Real.exp (u x - u (x - 1)) * ((u x - u (x - 1)) * Real.exp (-u x)) := by rw [h4]; ring
        _ ≤ Real.exp 1 * (Real.exp (-u (x - 1)) - Real.exp (-u x)) :=
            mul_le_mul h2 h3 (mul_nonneg hdu_nn (Real.exp_nonneg _)) (Real.exp_nonneg _)
    have hrt : rankTail r a x ≤ Real.exp (-u (x - 1)) := by
      simpa only [u, show r + (x - 1) = r + x - 1 by omega] using
        rankTail_le_exp_half hr hra hx.1 hx.2
    have hcoeff : (((r + x : ℕ) : ℝ) ^ 2 - ((r + x - 1 : ℕ) : ℝ) ^ 2) / (a : ℝ) =
        2 * (u x - u (x - 1)) := by rw [hdu]; ring
    rw [hcoeff]
    calc 2 * (u x - u (x - 1)) * rankTail r a x
        ≤ 2 * (u x - u (x - 1)) * Real.exp (-u (x - 1)) :=
          mul_le_mul_of_nonneg_left hrt (by linarith)
      _ = 2 * ((u x - u (x - 1)) * Real.exp (-u (x - 1))) := by ring
      _ ≤ 2 * (Real.exp 1 * (Real.exp (-u (x - 1)) - Real.exp (-u x))) :=
          mul_le_mul_of_nonneg_left hexp_diff (by norm_num)
      _ = 2 * Real.exp 1 * (Real.exp (-u (x - 1)) - Real.exp (-u x)) := by ring
  have htele : ∑ x ∈ Finset.Icc 1 d, (Real.exp (-u (x - 1)) - Real.exp (-u x)) =
      Real.exp (-u 0) - Real.exp (-u d) := by
    have hgen : ∀ n : ℕ, 1 ≤ n →
        ∑ x ∈ Finset.Icc 1 n, (Real.exp (-u (x - 1)) - Real.exp (-u x)) =
          Real.exp (-u 0) - Real.exp (-u n) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hsub : k + 1 - 1 = k := by omega
          rw [hIcc, Finset.sum_insert (by simp), ih (by omega), hsub]; ring
    exact hgen d hd
  calc ∑ x ∈ Finset.Icc 1 d,
        ((((r + x : ℕ) : ℝ) ^ 2 - ((r + x - 1 : ℕ) : ℝ) ^ 2) / (a : ℝ)) * rankTail r a x
      ≤ ∑ x ∈ Finset.Icc 1 d, 2 * Real.exp 1 * (Real.exp (-u (x - 1)) - Real.exp (-u x)) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.exp 1 * (Real.exp (-u 0) - Real.exp (-u d)) := by
        rw [← Finset.mul_sum, htele]
    _ ≤ 2 * Real.exp 1 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hu0 : u 0 = 0 := by simp [u]
        rw [hu0, neg_zero, Real.exp_zero]
        linarith [Real.exp_nonneg (-u d)]
    _ ≤ 8 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hexp_half : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hexp1 : Real.exp 1 ≤ 4 := by
          have : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        linarith

private lemma recordKernel_expect_ratio_le {r a : ℕ} (hr : 1 ≤ r) (hra : r < a) :
    ∫ z', ((z'.1 : ℝ) ^ 2 / (z'.2 : ℝ)) ∂(recordKernel (r, a)) ≤
      (7 / 10 : ℝ) * ((r : ℝ) ^ 2 / (a : ℝ) + 8) := by
  -- Use `lintegral` on `ℕ × ℕ` (discrete sum) to avoid integrability boilerplate, then convert.
  have hnonneg : ∀ z' : ℕ × ℕ, (0 : ℝ) ≤ (z'.1 : ℝ) ^ 2 / (z'.2 : ℝ) := fun z' => by positivity
  have hle_a : ∀ᵐ z' ∂(recordKernel (r, a)),
      ((z'.1 : ℝ) ^ 2 / (z'.2 : ℝ)) ≤ (z'.1 : ℝ) ^ 2 / (a : ℝ) := by
    rw [ae_iff]
    have hsub : {z' : ℕ × ℕ | ¬ ((z'.1 : ℝ) ^ 2 / (z'.2 : ℝ) ≤ (z'.1 : ℝ) ^ 2 / (a : ℝ))} ⊆
        {z' | z'.2 ≤ a} := by
      intro z' hz'
      simp only [mem_ofPred_eq] at hz' ⊢
      by_contra hgt
      have hlt : a < z'.2 := by omega
      apply hz'
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hlt.le)
    refine measure_mono_null hsub ?_
    rw [recordKernel_apply_set hr hra]
    refine tsum_eq_zero_iff.mpr fun w => ?_
    by_cases hw : w.2 ≤ a
    · simp [recordStepPMF, hw, not_lt.mpr hw]
    · simp [hw]
  have hint_a : Integrable (fun z' : ℕ × ℕ => ((z'.1 : ℝ) ^ 2 / (a : ℝ)))
      (recordKernel (r, a)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
      ((a : ℝ) ^ 2 / (a : ℝ)) ?_
    have hle : ∀ᵐ z' ∂(recordKernel (r, a)), z'.1 ≤ a := by
      rw [ae_iff]
      have heq : {z' : ℕ × ℕ | ¬ z'.1 ≤ a} = {z' | r + (a - r + 1) ≤ z'.1} := by
        ext z'; simp only [mem_ofPred_eq]; omega
      rw [heq, recordKernel_tail_ge hr hra]
      simp [rankTail, show a - r < a - r + 1 by omega]
    filter_upwards [hle] with z' hz'
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right
      (sq_le_sq' (by linarith [show (0 : ℝ) ≤ z'.1 by positivity]) (by exact_mod_cast hz'))
      (by positivity)
  have hint_ratio : Integrable (fun z' : ℕ × ℕ => ((z'.1 : ℝ) ^ 2 / (z'.2 : ℝ)))
      (recordKernel (r, a)) :=
    hint_a.mono' (Measurable.aestronglyMeasurable (measurable_of_countable _))
      (hle_a.mono fun z' hz' => by rw [Real.norm_of_nonneg (by positivity)]; exact hz')
  -- Compute via `ofReal_integral_eq_lintegral_ofReal` and `lintegral_sum_measure`
  have hl_eq : ∫⁻ z', ENNReal.ofReal ((z'.1 : ℝ) ^ 2 / (z'.2 : ℝ)) ∂(recordKernel (r, a)) ≤
      ENNReal.ofReal ((7 / 10 : ℝ) * ((r : ℝ) ^ 2 / (a : ℝ) + 8)) := by
    have hkern : recordKernel (r, a) =
        Measure.sum fun w : ℕ × ℕ => recordStepPMF r a w.1 w.2 • Measure.dirac w := by
      change (if 1 ≤ r ∧ r < a then _ else _) = _
      simp [hr, hra]
    rw [hkern, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul]
    rw [tsum_prod']
    -- Collapse outer sum to `Finset.Icc (r + 1) a`
    have houter : (∑' r' : ℕ, ∑' a' : ℕ,
        recordStepPMF r a r' a' * ENNReal.ofReal ((r' : ℝ) ^ 2 / (a' : ℝ))) =
        ∑ r' ∈ Finset.Icc (r + 1) a,
          ∑' a' : ℕ, recordStepPMF r a r' a' * ENNReal.ofReal ((r' : ℝ) ^ 2 / (a' : ℝ)) := by
      rw [tsum_eq_sum]
      intro r' hr'
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr'
      refine tsum_eq_zero_iff.mpr fun a' => ?_
      have hnot : ¬ (r < r' ∧ r' ≤ a ∧ a < a') := by omega
      simp [recordStepPMF, hnot]
    rw [houter]
    have hinner : ∀ r' ∈ Finset.Icc (r + 1) a,
        (∑' a' : ℕ, recordStepPMF r a r' a' * ENNReal.ofReal ((r' : ℝ) ^ 2 / (a' : ℝ))) ≤
          ENNReal.ofReal (7 / 10) *
            (ENNReal.ofReal ((r' : ℝ) ^ 2 / (a : ℝ)) * recordKernel (r, a) {z | z.1 = r'}) := by
      intro r' hr'
      simp only [Finset.mem_Icc] at hr'
      have hrr' : r < r' := by omega
      have hr'a : r' ≤ a := hr'.2
      have hf_eq := recordKernel_fst_eq hr hra hrr' hr'a
      rw [hf_eq]
      -- Factor out `rankTail r a (r' - r) * (2 * r' / (a + r')) * ((r')^2 / a)`
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hshift :
          (∑' a' : ℕ, recordStepPMF r a r' a' * ENNReal.ofReal ((r' : ℝ) ^ 2 / (a' : ℝ))) =
          ENNReal.ofReal (((r' : ℝ) ^ 2 / (a : ℝ)) *
            (rankTail r a (r' - r) * (2 * (r' : ℝ) / ((a : ℝ) + (r' : ℝ))))) *
          ∑' y : ℕ, ENNReal.ofReal (if 1 ≤ y then
            ((a : ℝ) / ((a + y : ℕ) : ℝ)) *
              ((a + (r' : ℝ)) / (((a + (r' : ℝ) + y - 1) * (a + (r' : ℝ) + y)))) else 0) := by
        rw [← ENNReal.tsum_mul_left]
        conv_lhs =>
          rw [← tsum_subtype_eq_of_support_subset (s := Ioi a) (by
            intro a' ha'; simp only [Function.mem_support, ne_eq] at ha'
            by_contra hnot; simp only [mem_Ioi, not_lt] at hnot
            exact ha' (by simp [recordStepPMF, not_lt.mpr hnot]))]
        conv_rhs =>
          rw [← tsum_subtype_eq_of_support_subset (s := Ici (1 : ℕ)) (by
            intro y hy; simp only [Function.mem_support, ne_eq] at hy
            by_contra hnot; simp only [mem_Ici, not_le] at hnot
            exact hy (by simp [show ¬ 1 ≤ y by omega]))]
        let e : Ici (1 : ℕ) ≃ Ioi a :=
          { toFun := fun y => ⟨a + y.1, show a < a + y.1 by
              have := y.2; simp only [mem_Ici] at this; omega⟩
            invFun := fun a' => ⟨a'.1 - a, show 1 ≤ a'.1 - a by
              have := a'.2; simp only [mem_Ioi] at this; omega⟩
            left_inv := fun y => Subtype.ext (by dsimp only; omega)
            right_inv := fun a' => Subtype.ext (by
              dsimp only; have := a'.2; simp only [mem_Ioi] at this; omega) }
        rw [← Equiv.tsum_eq e]
        refine tsum_congr fun y => ?_
        have hy1 : 1 ≤ y.1 := y.2
        have hlt : a < a + y.1 := by omega
        simp only [e, Equiv.coe_fn_mk, recordStepPMF, hrr', hr'a, hlt, and_self, hy1, ↓reduceIte]
        have hcast : ((a + y.1 : ℕ) : ℝ) = (a : ℝ) + (y.1 : ℝ) := by push_cast; ring
        have hden_pos : (0 : ℝ) < (a : ℝ) + (r' : ℝ) + (y.1 : ℝ) - 1 := by
          have : (1 : ℝ) ≤ y.1 := by exact_mod_cast hy1
          linarith [show (0 : ℝ) ≤ r' by positivity]
        have hden_pos2 : (0 : ℝ) < ((a + y.1 : ℕ) : ℝ) + (r' : ℝ) - 1 := by
          rw [hcast]; linarith
        rw [← ENNReal.ofReal_mul (by
          exact mul_nonneg (rankTail_nonneg _ _ _) (by positivity)),
          ← ENNReal.ofReal_mul (by
          exact mul_nonneg (by positivity) (mul_nonneg (rankTail_nonneg _ _ _) (by positivity)))]
        congr 1
        have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
        have har_ne : (a : ℝ) + (r' : ℝ) ≠ 0 := by positivity
        have hden_ne : (a : ℝ) + (r' : ℝ) + (y.1 : ℝ) - 1 ≠ 0 := hden_pos.ne'
        rw [hcast]
        have hden_ne2 : (a : ℝ) + (y.1 : ℝ) + (r' : ℝ) - 1 ≠ 0 := by linarith
        field_simp [ha_ne, har_ne, hden_ne, hden_ne2]
        ring
      rw [hshift]
      have htsum_le : (∑' y : ℕ, ENNReal.ofReal (if 1 ≤ y then
          ((a : ℝ) / ((a + y : ℕ) : ℝ)) *
            ((a + (r' : ℝ)) / (((a + (r' : ℝ) + y - 1) * (a + (r' : ℝ) + y)))) else 0)) ≤
          ENNReal.ofReal (7 / 10) := by
        have hle_real := arrival_ratio_tsum_le (a := a) (r' := r') (by omega) (by omega)
        have hsumm : Summable (fun y : ℕ => if 1 ≤ y then
            ((a : ℝ) / ((a + y : ℕ) : ℝ)) *
              ((a + (r' : ℝ)) / (((a + (r' : ℝ) + y - 1) * (a + (r' : ℝ) + y)))) else 0) := by
          have hdom : Summable (fun y : ℕ => if 1 ≤ y then
              (a + (r' : ℝ)) / (((a + (r' : ℝ) + y - 1) * (a + (r' : ℝ) + y))) else 0) := by
            have hs : Summable (fun k : ℕ =>
                ((a : ℝ) + r') *
                  (1 / ((((a + r' + k : ℕ) : ℝ) * ((a + r' + k + 1 : ℕ) : ℝ))))) := by
              have hbase : HasSum (fun k : ℕ =>
                  1 / ((((a + r' + k : ℕ) : ℝ) * ((a + r' + k + 1 : ℕ) : ℝ))))
                  (1 / ((a + r' : ℕ) : ℝ)) := by
                have hpart : ∀ N : ℕ,
                    ∑ k ∈ Finset.range N,
                      (1 / ((((a + r' + k : ℕ) : ℝ) * ((a + r' + k + 1 : ℕ) : ℝ)))) =
                      1 / ((a + r' : ℕ) : ℝ) - 1 / (((a + r' + N : ℕ) : ℝ)) := by
                  intro N
                  induction N with
                  | zero => simp
                  | succ N ih =>
                    rw [Finset.sum_range_succ, ih]; push_cast
                    have h1' : (a + r' : ℝ) ≠ 0 := by positivity
                    have h2' : (a + r' + N : ℝ) ≠ 0 := by positivity
                    have h3' : (a + r' + N + 1 : ℝ) ≠ 0 := by positivity
                    field_simp [h1', h2', h3']; ring
                rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
                simp_rw [hpart]
                have ht0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((a + r' + N : ℕ) : ℝ)) atTop (𝓝 0) := by
                  refine tendsto_const_nhds.div_atTop ?_
                  exact (Filter.tendsto_atTop_add_const_left atTop ((a + r' : ℕ) : ℝ)
                    tendsto_natCast_atTop_atTop).congr fun N => by push_cast; rfl
                simpa using tendsto_const_nhds.sub ht0
              exact hbase.summable.mul_left _
            rw [← summable_nat_add_iff 1]
            refine hs.congr fun k => ?_
            simp only [show 1 ≤ k + 1 by omega, ↓reduceIte]
            push_cast; ring
          refine Summable.of_nonneg_of_le (fun y => by
            split_ifs with hy
            · have : (1 : ℝ) ≤ y := by exact_mod_cast hy
              have : (0 : ℝ) < (a : ℝ) + (r' : ℝ) + (y : ℝ) - 1 := by
                linarith [show (0 : ℝ) ≤ r' by positivity]
              positivity
            · rfl) (fun y => ?_) hdom
          split_ifs with hy
          · have : (1 : ℝ) ≤ y := by exact_mod_cast hy
            have : (0 : ℝ) < (a : ℝ) + (r' : ℝ) + (y : ℝ) - 1 := by
              linarith [show (0 : ℝ) ≤ r' by positivity]
            refine mul_le_of_le_one_left (by positivity) ?_
            rw [div_le_one (by positivity)]; exact_mod_cast (Nat.le_add_right a y)
          · rfl
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => by
          split_ifs with hy
          · have : (1 : ℝ) ≤ y := by exact_mod_cast hy
            have : (0 : ℝ) < (a : ℝ) + (r' : ℝ) + (y : ℝ) - 1 := by
              linarith [show (0 : ℝ) ≤ r' by positivity]
            positivity
          · rfl) hsumm]
        exact ENNReal.ofReal_le_ofReal hle_real
      calc _ ≤ ENNReal.ofReal (((r' : ℝ) ^ 2 / (a : ℝ)) *
              (rankTail r a (r' - r) * (2 * (r' : ℝ) / ((a : ℝ) + (r' : ℝ))))) *
              ENNReal.ofReal (7 / 10) := by gcongr
        _ = ENNReal.ofReal (7 / 10) *
              (ENNReal.ofReal ((r' : ℝ) ^ 2 / (a : ℝ)) *
                ENNReal.ofReal (rankTail r a (r' - r) - rankTail r a (r' - r + 1))) := by
            rw [rankTail_sub_succ hr hrr' hr'a, ENNReal.ofReal_mul (by positivity), mul_comm]
    calc ∑ r' ∈ Finset.Icc (r + 1) a,
          ∑' a' : ℕ, recordStepPMF r a r' a' * ENNReal.ofReal ((r' : ℝ) ^ 2 / (a' : ℝ))
        ≤ ∑ r' ∈ Finset.Icc (r + 1) a,
            ENNReal.ofReal (7 / 10) *
              (ENNReal.ofReal ((r' : ℝ) ^ 2 / (a : ℝ)) * recordKernel (r, a) {z | z.1 = r'}) :=
          Finset.sum_le_sum hinner
      _ = ENNReal.ofReal (7 / 10) *
            ∑ r' ∈ Finset.Icc (r + 1) a,
              ENNReal.ofReal ((r' : ℝ) ^ 2 / (a : ℝ)) * recordKernel (r, a) {z | z.1 = r'} := by
          rw [← Finset.mul_sum]
      _ = ENNReal.ofReal (7 / 10) *
            ENNReal.ofReal (∫ z', ((z'.1 : ℝ) ^ 2 / (a : ℝ)) ∂(recordKernel (r, a))) := by
          congr 1
          rw [ofReal_integral_eq_lintegral_ofReal hint_a
            (Filter.Eventually.of_forall fun z' => by positivity)]
          rw [hkern, lintegral_sum_measure]
          simp_rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _),
            smul_eq_mul]
          rw [tsum_prod', tsum_eq_sum (s := Finset.Icc (r + 1) a)]
          · refine Finset.sum_congr rfl fun r' hr' => ?_
            simp only [Finset.mem_Icc] at hr'
            dsimp only
            rw [← hkern, ENNReal.tsum_mul_right, mul_comm]
            congr 1
            rw [recordKernel_apply_set hr hra, tsum_prod',
              tsum_eq_single r' (fun b hb => tsum_eq_zero_iff.mpr fun a' => by simp [hb])]
            exact tsum_congr fun a' => by simp
          · intro r' hr'
            simp only [Finset.mem_Icc, not_and_or, not_le] at hr'
            exact tsum_eq_zero_iff.mpr fun a' => by
              have : ¬ (r < r' ∧ r' ≤ a ∧ a < a') := by omega
              simp [recordStepPMF, this]
      _ ≤ ENNReal.ofReal (7 / 10) * ENNReal.ofReal ((r : ℝ) ^ 2 / (a : ℝ) + 8) := by
          have := ENNReal.ofReal_le_ofReal (recordKernel_expect_rSq_div_a hr hra)
          gcongr
      _ = ENNReal.ofReal ((7 / 10 : ℝ) * ((r : ℝ) ^ 2 / (a : ℝ) + 8)) :=
          (ENNReal.ofReal_mul (by norm_num)).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ratio
    (Filter.Eventually.of_forall hnonneg)] at hl_eq
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hl_eq

private lemma record_step_integral (n : ℕ) (f : ((i : ↥(Finset.Iic n)) → ℕ × ℕ) × (ℕ × ℕ) → ℝ)
    (hf_meas : Measurable f)
    (hf_int : Integrable (fun ω =>
      f (Preorder.frestrictLe n (fun i => record i ω), record (n + 1) ω)) treeMeasure) :
    ∫ ω, f (Preorder.frestrictLe n (fun i => record i ω), record (n + 1) ω) ∂treeMeasure =
      ∫ ω, (∫ z', f (Preorder.frestrictLe n (fun i => record i ω), z')
        ∂(recordKernel (record n ω))) ∂treeMeasure := by
  have hmeas_path : Measurable (fun ω i => record i ω) := Measurable.of_eval measurable_record
  have hmeas_pair : Measurable (fun ω =>
      (Preorder.frestrictLe n (fun i => record i ω), record (n + 1) ω)) :=
    ((Preorder.measurable_frestrictLe n).comp hmeas_path).prodMk (measurable_record (n + 1))
  have hmeas_past : Measurable (fun ω => Preorder.frestrictLe n (fun i => record i ω)) :=
    (Preorder.measurable_frestrictLe n).comp hmeas_path
  have hlaw : treeMeasure.map (fun ω =>
      (Preorder.frestrictLe n (fun i => record i ω), record (n + 1) ω)) =
      treeMeasure.map (fun ω => Preorder.frestrictLe n (fun i => record i ω)) ⊗ₘ
        markovLiftKernel recordKernel n := by
    have hprob0 : IsProbabilityMeasure (treeMeasure.map (record 0)) :=
      ⟨by rw [Measure.map_apply (measurable_record 0) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hmc := record_hasLaw_markovChainMeasure.map_eq
    have h1 : treeMeasure.map (fun ω =>
        (Preorder.frestrictLe n (fun i => record i ω), record (n + 1) ω)) =
        (treeMeasure.map (fun ω i => record i ω)).map
          (fun x : ℕ → ℕ × ℕ => (Preorder.frestrictLe n x, x (n + 1))) := by
      rw [Measure.map_map ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
        hmeas_path]
      rfl
    have h2 : treeMeasure.map (fun ω => Preorder.frestrictLe n (fun i => record i ω)) =
        (treeMeasure.map (fun ω i => record i ω)).map (Preorder.frestrictLe n) := by
      rw [Measure.map_map (Preorder.measurable_frestrictLe n) hmeas_path]
      rfl
    rw [h1, h2, hmc]
    exact (@Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (fun _ : ℕ => ℕ × ℕ) _ (markovLiftKernel recordKernel) _
      (treeMeasure.map (record 0)) hprob0 n).symm
  have hf_int_map : Integrable f
      (treeMeasure.map (fun ω => Preorder.frestrictLe n (fun i => record i ω)) ⊗ₘ
        markovLiftKernel recordKernel n) := by
    rw [← hlaw]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hmeas_pair.aemeasurable).mpr hf_int
  calc ∫ ω, f (Preorder.frestrictLe n (fun i => record i ω), record (n + 1) ω) ∂treeMeasure
      = ∫ p, f p ∂(treeMeasure.map (fun ω =>
          (Preorder.frestrictLe n (fun i => record i ω), record (n + 1) ω))) :=
        (integral_map hmeas_pair.aemeasurable hf_meas.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(treeMeasure.map (fun ω => Preorder.frestrictLe n (fun i => record i ω)) ⊗ₘ
          markovLiftKernel recordKernel n) := by rw [hlaw]
    _ = ∫ x, (∫ z', f (x, z') ∂(markovLiftKernel recordKernel n x))
          ∂(treeMeasure.map (fun ω => Preorder.frestrictLe n (fun i => record i ω))) :=
        Measure.integral_compProd hf_int_map
    _ = ∫ ω, (∫ z', f (Preorder.frestrictLe n (fun i => record i ω), z')
          ∂(recordKernel (record n ω))) ∂treeMeasure := by
        rw [integral_map hmeas_past.aemeasurable]
        · rfl
        · exact (hf_meas.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable

private lemma record_expect_ratio_le (j : ℕ) :
    Integrable (fun ω => ((record j ω).1 : ℝ) ^ 2 / (record j ω).2) treeMeasure ∧
    ∫ ω, ((record j ω).1 : ℝ) ^ 2 / (record j ω).2 ∂treeMeasure ≤ 19 := by
  induction j with
  | zero =>
    have hbd : ∀ᵐ ω ∂treeMeasure, ((record 0 ω).1 : ℝ) ^ 2 / (record 0 ω).2 ≤ 1 / 2 := by
      filter_upwards [record_chain_law.1, record_ae_valid] with ω h1 h2
      have hr : (record 0 ω).1 = 1 := h1.1
      have ha : (2 : ℝ) ≤ ((record 0 ω).2 : ℝ) := by exact_mod_cast h2.2 0
      rw [hr]; norm_num
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num) ha
    have hint : Integrable (fun ω => ((record 0 ω).1 : ℝ) ^ 2 / (record 0 ω).2) treeMeasure := by
      refine Integrable.of_bound
        ((measurable_of_countable (fun z : ℕ × ℕ => (z.1 : ℝ) ^ 2 / (z.2 : ℝ))).comp
          (measurable_record 0)).aestronglyMeasurable (1 / 2) ?_
      filter_upwards [hbd] with ω hω
      rw [Real.norm_of_nonneg (by positivity)]; exact hω
    refine ⟨hint, ?_⟩
    calc ∫ ω, ((record 0 ω).1 : ℝ) ^ 2 / (record 0 ω).2 ∂treeMeasure
        ≤ ∫ _ω, (1 / 2 : ℝ) ∂treeMeasure :=
          integral_mono_ae hint (integrable_const _) hbd
      _ = 1 / 2 := by simp
      _ ≤ 19 := by norm_num
  | succ j ih =>
    -- Use `lintegral` via `record_hasLaw_markovChainMeasure` to get both integrability and bound!
    let g : ℕ × ℕ → ℝ := fun z => (z.1 : ℝ) ^ 2 / (z.2 : ℝ)
    have hmeas_path : Measurable (fun ω i => record i ω) := Measurable.of_eval measurable_record
    have hmeas_pair : Measurable (fun ω =>
        (Preorder.frestrictLe j (fun i => record i ω), record (j + 1) ω)) :=
      ((Preorder.measurable_frestrictLe j).comp hmeas_path).prodMk (measurable_record (j + 1))
    have hmeas_past : Measurable (fun ω => Preorder.frestrictLe j (fun i => record i ω)) :=
      (Preorder.measurable_frestrictLe j).comp hmeas_path
    have hprob0 : IsProbabilityMeasure (treeMeasure.map (record 0)) :=
      ⟨by rw [Measure.map_apply (measurable_record 0) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hlaw : treeMeasure.map (fun ω =>
        (Preorder.frestrictLe j (fun i => record i ω), record (j + 1) ω)) =
        treeMeasure.map (fun ω => Preorder.frestrictLe j (fun i => record i ω)) ⊗ₘ
          markovLiftKernel recordKernel j := by
      have h1 : treeMeasure.map (fun ω =>
          (Preorder.frestrictLe j (fun i => record i ω), record (j + 1) ω)) =
          (treeMeasure.map (fun ω i => record i ω)).map
            (fun x : ℕ → ℕ × ℕ => (Preorder.frestrictLe j x, x (j + 1))) := by
        rw [Measure.map_map ((Preorder.measurable_frestrictLe j).prodMk
          (measurable_pi_apply (j + 1)))
          hmeas_path]; rfl
      have h2 : treeMeasure.map (fun ω => Preorder.frestrictLe j (fun i => record i ω)) =
          (treeMeasure.map (fun ω i => record i ω)).map (Preorder.frestrictLe j) := by
        rw [Measure.map_map (Preorder.measurable_frestrictLe j) hmeas_path]; rfl
      rw [h1, h2, record_hasLaw_markovChainMeasure.map_eq]
      exact (@Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (fun _ : ℕ => ℕ × ℕ) _ (markovLiftKernel recordKernel) _
        (treeMeasure.map (record 0)) hprob0 j).symm
    have hl_le : ∫⁻ ω, ENNReal.ofReal (g (record (j + 1) ω)) ∂treeMeasure ≤ ENNReal.ofReal 19 := by
      have hmeas_g : Measurable (fun p : ((i : ↥(Finset.Iic j)) → ℕ × ℕ) × (ℕ × ℕ) =>
          ENNReal.ofReal (g p.2)) :=
        ENNReal.measurable_ofReal.comp ((measurable_of_countable g).comp measurable_snd)
      calc ∫⁻ ω, ENNReal.ofReal (g (record (j + 1) ω)) ∂treeMeasure
          = ∫⁻ p, ENNReal.ofReal (g p.2) ∂(treeMeasure.map (fun ω =>
              (Preorder.frestrictLe j (fun i => record i ω), record (j + 1) ω))) :=
            (lintegral_map hmeas_g hmeas_pair).symm
        _ = ∫⁻ p, ENNReal.ofReal (g p.2) ∂(treeMeasure.map
              (fun ω => Preorder.frestrictLe j (fun i => record i ω)) ⊗ₘ
              markovLiftKernel recordKernel j) := by rw [hlaw]
        _ = ∫⁻ x, (∫⁻ z', ENNReal.ofReal (g z') ∂(markovLiftKernel recordKernel j x))
              ∂(treeMeasure.map (fun ω => Preorder.frestrictLe j (fun i => record i ω))) :=
            Measure.lintegral_compProd hmeas_g
        _ = ∫⁻ ω, (∫⁻ z', ENNReal.ofReal (g z') ∂(recordKernel (record j ω))) ∂treeMeasure := by
            rw [lintegral_map (hmeas_g.lintegral_kernel_prod_right') hmeas_past]
            rfl
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((7 / 10 : ℝ) * (g (record j ω) + 8)) ∂treeMeasure := by
            refine lintegral_mono_ae ?_
            filter_upwards [record_ae_valid] with ω hω
            have h1 := (hω.1 j).1
            have h2 := (hω.1 j).2.1
            have hbound := recordKernel_expect_ratio_le h1 h2
            -- Convert `recordKernel_expect_ratio_le` to `lintegral`
            have hint_a : Integrable (fun z' : ℕ × ℕ => ((z'.1 : ℝ) ^ 2 / ((record j ω).2 : ℝ)))
                (recordKernel (record j ω)) := by
              refine Integrable.of_bound
                (Measurable.aestronglyMeasurable (measurable_of_countable _))
                (((record j ω).2 : ℝ) ^ 2 / ((record j ω).2 : ℝ)) ?_
              have hle : ∀ᵐ z' ∂(recordKernel (record j ω)), z'.1 ≤ (record j ω).2 := by
                rw [ae_iff]
                have heq : {z' : ℕ × ℕ | ¬ z'.1 ≤ (record j ω).2} =
                    {z' | (record j ω).1 + ((record j ω).2 - (record j ω).1 + 1) ≤ z'.1} := by
                  ext z'; simp only [mem_ofPred_eq]; omega
                rw [heq, recordKernel_tail_ge h1 h2]
                simp [rankTail, show (record j ω).2 - (record j ω).1 <
                  (record j ω).2 - (record j ω).1 + 1 by omega]
              filter_upwards [hle] with z' hz'
              rw [Real.norm_of_nonneg (by positivity)]
              exact div_le_div_of_nonneg_right
                (sq_le_sq' (by linarith [show (0 : ℝ) ≤ z'.1 by positivity])
                  (by exact_mod_cast hz'))
                (by positivity)
            have hint_g : Integrable g (recordKernel (record j ω)) := by
              refine hint_a.mono' (Measurable.aestronglyMeasurable (measurable_of_countable _)) ?_
              have hgt : ∀ᵐ z' ∂(recordKernel (record j ω)), (record j ω).2 < z'.2 := by
                rw [ae_iff]
                rw [show record j ω = ((record j ω).1, (record j ω).2) from rfl,
                  recordKernel_apply_set h1 h2]
                refine tsum_eq_zero_iff.mpr fun w => ?_
                by_cases hw : ¬ (record j ω).2 < w.2
                · simp [recordStepPMF, hw]
                · simp only [mem_ofPred_eq, hw, Set.indicator_of_notMem, not_false_eq_true]
              filter_upwards [hgt] with z' hz'
              rw [Real.norm_of_nonneg (by positivity)]
              exact div_le_div_of_nonneg_left (sq_nonneg _)
                (by exact_mod_cast (show 0 < (record j ω).2 by omega))
                (by exact_mod_cast hz'.le)
            rw [← ofReal_integral_eq_lintegral_ofReal hint_g
              (Filter.Eventually.of_forall fun z' => by positivity)]
            exact ENNReal.ofReal_le_ofReal hbound
        _ = ENNReal.ofReal (∫ ω, ((7 / 10 : ℝ) * (g (record j ω) + 8)) ∂treeMeasure) := by
            have hint_rhs : Integrable (fun ω => (7 / 10 : ℝ) * (g (record j ω) + 8)) treeMeasure :=
              (ih.1.add (integrable_const 8)).const_mul (7 / 10)
            rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
              (Filter.Eventually.of_forall fun ω => by positivity)]
        _ ≤ ENNReal.ofReal 19 := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_const_mul, integral_add ih.1 (integrable_const 8), integral_const]
            simp only [probReal_univ, one_smul]
            linarith [ih.2]
    have hint_succ : Integrable (fun ω => g (record (j + 1) ω)) treeMeasure := by
      refine ⟨(Measurable.comp (measurable_of_countable g)
        (measurable_record (j + 1))).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => by positivity)]
      exact lt_of_le_of_lt hl_le ENNReal.ofReal_lt_top
    refine ⟨hint_succ, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_succ
      (Filter.Eventually.of_forall fun ω => by positivity)] at hl_le
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hl_le

private lemma record_ratio_tail_le (j : ℕ) {K : ℝ} (hK : 0 < K) :
    treeMeasure.real {ω | K < ((record j ω).1 : ℝ) ^ 2 / (record j ω).2} ≤ 19 / K := by
  have ⟨hint, hle⟩ := record_expect_ratio_le j
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => by positivity :
      0 ≤ᵐ[treeMeasure] fun ω => ((record j ω).1 : ℝ) ^ 2 / (record j ω).2) hint K
  have hsub : {ω | K < ((record j ω).1 : ℝ) ^ 2 / (record j ω).2} ⊆
      {ω | K ≤ ((record j ω).1 : ℝ) ^ 2 / (record j ω).2} := fun _ h => le_of_lt (show K < _ from h)
  have hmono : treeMeasure.real {ω | K < ((record j ω).1 : ℝ) ^ 2 / (record j ω).2} ≤
      treeMeasure.real {ω | K ≤ ((record j ω).1 : ℝ) ^ 2 / (record j ω).2} :=
    measureReal_mono hsub
  rw [le_div_iff₀' hK]
  calc K * treeMeasure.real {ω | K < ((record j ω).1 : ℝ) ^ 2 / (record j ω).2}
      ≤ K * treeMeasure.real {ω | K ≤ ((record j ω).1 : ℝ) ^ 2 / (record j ω).2} :=
        mul_le_mul_of_nonneg_left hmono hK.le
    _ ≤ ∫ ω, ((record j ω).1 : ℝ) ^ 2 / (record j ω).2 ∂treeMeasure := hmarkov
    _ ≤ 19 := hle

/-! #### Quantile coupling for one step of `recordKernel` and `limitStepKernel` -/

private noncomputable def rQuant (r a : ℕ) (u : ℝ) : ℕ :=
  r + ((Finset.Icc 1 (a - r)).filter (fun x => 1 - u < rankTail r a x)).card

private noncomputable def yQuant (a r' : ℕ) (v : ℝ) : ℕ :=
  Nat.floor (((a + r' : ℕ) : ℝ) * (1 / v - 1)) + 1

private noncomputable def discStep (z : ℕ × ℕ) (uv : ℝ × ℝ) : ℕ × ℕ :=
  let r' := rQuant z.1 z.2 uv.1
  (r', z.2 + yQuant z.2 r' uv.2)

private noncomputable def limStep (x : ℝ) (uv : ℝ × ℝ) : ℝ × ℝ :=
  ((x + (-Real.log (1 - uv.1))) * uv.2, uv.2)

private noncomputable def unifPair : Measure (ℝ × ℝ) := unif01.prod unif01

private instance : IsProbabilityMeasure unifPair := by
  unfold unifPair; infer_instance

private lemma measurable_rQuant (r a : ℕ) : Measurable (rQuant r a) := by
  unfold rQuant
  refine (measurable_const (a := r)).add ?_
  have hsum : (fun u : ℝ =>
      ((Finset.Icc 1 (a - r)).filter (fun x => 1 - u < rankTail r a x)).card) =
      fun u => ∑ x ∈ Finset.Icc 1 (a - r), if 1 - u < rankTail r a x then 1 else 0 := by
    funext u; rw [Finset.card_filter]
  rw [hsum]
  refine Finset.measurable_sum _ fun x _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt (measurable_const.sub measurable_id) measurable_const

private lemma measurable_nat_floor : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_of_preimage_singleton fun n => ?_
  by_cases hn : n = 0
  · subst hn
    have heq : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Iio 1 := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_Iio, Nat.floor_eq_zero]
    rw [heq]; exact measurableSet_Iio
  · have heq : (Nat.floor : ℝ → ℕ) ⁻¹' {n} = Ico (n : ℝ) (n + 1 : ℝ) := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_Ico]
      constructor
      · intro h
        have hx0 : 0 ≤ x := by
          by_contra hneg; push Not at hneg
          exact hn (h ▸ Nat.floor_of_nonpos hneg.le)
        have h1 : (n : ℝ) ≤ x := by rw [← h]; exact Nat.floor_le hx0
        have h2 : x < (n : ℝ) + 1 := by rw [← h]; exact Nat.lt_floor_add_one x
        exact ⟨h1, h2⟩
      · intro ⟨h1, h2⟩
        have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) h1
        have hle : n ≤ Nat.floor x := (Nat.le_floor_iff hx0).mpr h1
        have hlt : Nat.floor x < n + 1 := (Nat.floor_lt hx0).mpr (by push_cast; exact h2)
        omega
    rw [heq]; exact measurableSet_Ico

private lemma measurable_yQuant (a r' : ℕ) : Measurable (yQuant a r') := by
  unfold yQuant
  exact (measurable_nat_floor.comp
    (measurable_const.mul ((measurable_const.div measurable_id).sub measurable_const))).add
    (measurable_const (a := (1 : ℕ)))

private lemma measurable_discStep (z : ℕ × ℕ) : Measurable (discStep z) := by
  unfold discStep
  refine (measurable_rQuant z.1 z.2 |>.comp measurable_fst).prodMk ?_
  refine (measurable_const (a := z.2)).add ?_
  refine measurable_of_preimage_singleton fun y => ?_
  have heq : (fun uv : ℝ × ℝ => yQuant z.2 (rQuant z.1 z.2 uv.1) uv.2) ⁻¹' {y} =
      ⋃ r' : ℕ, ((fun uv : ℝ × ℝ => rQuant z.1 z.2 uv.1) ⁻¹' {r'}) ∩
        ((fun uv : ℝ × ℝ => yQuant z.2 r' uv.2) ⁻¹' {y}) := by
    ext ⟨u, v⟩
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨rQuant z.1 z.2 u, rfl, h⟩, fun ⟨r', hr', hy⟩ => hr' ▸ hy⟩
  rw [heq]
  exact MeasurableSet.iUnion fun r' =>
    ((measurable_rQuant z.1 z.2 |>.comp measurable_fst) (MeasurableSet.singleton r')).inter
      ((measurable_yQuant z.2 r' |>.comp measurable_snd) (MeasurableSet.singleton y))

private lemma measurable_limStep : Measurable (fun p : ℝ × (ℝ × ℝ) => limStep p.1 p.2) := by
  unfold limStep
  have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => p.1) := measurable_fst
  have h2 : Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.1) := measurable_fst.comp measurable_snd
  have h3 : Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.2) := measurable_snd.comp measurable_snd
  exact ((h1.add ((Real.measurable_log.comp (measurable_const.sub h2)).neg)).mul h3).prodMk h3

private lemma rQuant_ge_iff {r a x : ℕ} (hr : 1 ≤ r) (hra : r < a) (hx1 : 1 ≤ x)
    (hx2 : x ≤ a - r) (u : ℝ) :
    r + x ≤ rQuant r a u ↔ 1 - u < rankTail r a x := by
  unfold rQuant
  rw [Nat.add_le_add_iff_left]
  constructor
  · intro hcard
    by_contra hnot
    have hsub : (Finset.Icc 1 (a - r)).filter (fun k => 1 - u < rankTail r a k) ⊆
        Finset.Icc 1 (x - 1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨hk.1.1, ?_⟩
      by_contra hgt
      have hxk : x ≤ k := by omega
      have := rankTail_antitone hr hra hxk
      linarith [hk.2]
    have hle := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hle
    omega
  · intro hlt
    have hsub : Finset.Icc 1 x ⊆
        (Finset.Icc 1 (a - r)).filter (fun k => 1 - u < rankTail r a k) := by
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨hk.1, by omega⟩, ?_⟩
      exact lt_of_lt_of_le hlt (rankTail_antitone hr hra hk.2)
    have hle := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hle
    omega

private lemma rQuant_bounds {r a : ℕ} (hr : 1 ≤ r) (hra : r < a) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    r < rQuant r a u ∧ rQuant r a u ≤ a := by
  have hge1 : r + 1 ≤ rQuant r a u := by
    rw [rQuant_ge_iff hr hra le_rfl (by omega) u, rankTail_one hra]
    linarith [hu.1]
  have hle : rQuant r a u ≤ a := by
    unfold rQuant
    have hc : ((Finset.Icc 1 (a - r)).filter (fun x => 1 - u < rankTail r a x)).card ≤
        (Finset.Icc 1 (a - r)).card := Finset.card_filter_le _ _
    simp only [Nat.card_Icc] at hc
    omega
  exact ⟨by omega, hle⟩

private lemma rQuant_eq_iff {r a r' : ℕ} (hr : 1 ≤ r) (hrr' : r < r') (hr'a : r' ≤ a)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    rQuant r a u = r' ↔
      rankTail r a (r' - r + 1) ≤ 1 - u ∧ 1 - u < rankTail r a (r' - r) := by
  have hra : r < a := by omega
  have hge : r' ≤ rQuant r a u ↔ 1 - u < rankTail r a (r' - r) := by
    have := rQuant_ge_iff (r := r) (a := a) (x := r' - r) hr hra (by omega) (by omega) u
    rwa [show r + (r' - r) = r' by omega] at this
  have hle : rQuant r a u ≤ r' ↔ rankTail r a (r' - r + 1) ≤ 1 - u := by
    by_cases hlast : r' = a
    · subst hlast
      have hgt : r' - r < r' - r + 1 := by omega
      have hz : rankTail r r' (r' - r + 1) = 0 := by simp [rankTail, hgt]
      rw [hz]
      exact ⟨fun _ => by linarith [hu.2], fun _ => (rQuant_bounds hr hra hu).2⟩
    · have hlt := rQuant_ge_iff (r := r) (a := a) (x := r' - r + 1) hr hra (by omega) (by omega) u
      rw [show r + (r' - r + 1) = r' + 1 by omega] at hlt
      constructor
      · intro h; by_contra hnot; push Not at hnot; have := hlt.mpr hnot; omega
      · intro h; by_contra hnot; push Not at hnot; have := hlt.mp (by omega); linarith
  constructor
  · intro heq; exact ⟨hle.mp heq.le, hge.mp heq.ge⟩
  · intro ⟨h1, h2⟩; exact le_antisymm (hle.mpr h1) (hge.mpr h2)

private lemma yQuant_ge_iff {a r' y : ℕ} (ha : 1 ≤ a) (hy : 1 ≤ y) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    y ≤ yQuant a r' v ↔ v ≤ arrivalTail a r' y := by
  unfold yQuant arrivalTail
  have hy0 : y ≠ 0 := by omega
  simp only [hy0, ↓reduceIte]
  have hv_pos : 0 < v := hv.1
  have harg_nn : 0 ≤ ((a + r' : ℕ) : ℝ) * (1 / v - 1) := by
    refine mul_nonneg (by positivity) ?_
    rw [sub_nonneg, one_le_div hv_pos]; exact hv.2.le
  have hden_pos : (0 : ℝ) < (a : ℝ) + (r' : ℝ) + (y : ℝ) - 1 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy
    have : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
    linarith
  have hnum_pos : (0 : ℝ) < (a : ℝ) + (r' : ℝ) := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  constructor
  · intro h
    have hfl : y - 1 ≤ Nat.floor (((a + r' : ℕ) : ℝ) * (1 / v - 1)) := by omega
    have hle : ((y - 1 : ℕ) : ℝ) ≤ ((a + r' : ℕ) : ℝ) * (1 / v - 1) :=
      (Nat.le_floor_iff harg_nn).mp hfl
    rw [Nat.cast_sub hy, Nat.cast_one, Nat.cast_add] at hle
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hle hv_pos.le
    have h1 : ((a : ℝ) + (r' : ℝ)) * (1 / v - 1) * v = ((a : ℝ) + (r' : ℝ)) * (1 - v) := by
      field_simp [hv_pos.ne']
    rw [h1] at hmul
    nlinarith
  · intro h
    rw [le_div_iff₀ hden_pos] at h
    suffices hfl : y - 1 ≤ Nat.floor (((a + r' : ℕ) : ℝ) * (1 / v - 1)) by omega
    rw [Nat.le_floor_iff harg_nn, Nat.cast_sub hy, Nat.cast_one, Nat.cast_add]
    have h1 : ((y : ℝ) - 1) * v ≤ ((a : ℝ) + (r' : ℝ)) * (1 - v) := by nlinarith
    have h2 : (y : ℝ) - 1 ≤ ((a : ℝ) + (r' : ℝ)) * (1 - v) / v := (le_div_iff₀ hv_pos).mpr h1
    have h3 : ((a : ℝ) + (r' : ℝ)) * (1 - v) / v = ((a : ℝ) + (r' : ℝ)) * (1 / v - 1) := by
      field_simp [hv_pos.ne']
    linarith

private lemma unif01_Ioo_sub_measure {α β : ℝ} (h0 : 0 ≤ α) (_hab : α ≤ β) (h1 : β ≤ 1) :
    unif01 {u : ℝ | α ≤ 1 - u ∧ 1 - u < β} = ENNReal.ofReal (β - α) := by
  unfold unif01
  rw [Measure.restrict_apply']
  · have heq : {u : ℝ | α ≤ 1 - u ∧ 1 - u < β} ∩ Ioo (0 : ℝ) 1 = Ioc (1 - β) (1 - α) ∩ Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ioc]; constructor <;>
        (intro ⟨⟨h1', h2'⟩, h3', h4'⟩; exact ⟨⟨by linarith, by linarith⟩, h3', h4'⟩)
    rw [heq]
    have hsub : Ioo (1 - β) (1 - α) ⊆ Ioc (1 - β) (1 - α) ∩ Ioo 0 1 := by
      intro u ⟨hu1, hu2⟩
      exact ⟨⟨hu1, hu2.le⟩, by linarith, by linarith⟩
    have hsup : Ioc (1 - β) (1 - α) ∩ Ioo 0 1 ⊆ Ioc (1 - β) (1 - α) := inter_subset_left
    have hlo : volume (Ioo (1 - β) (1 - α)) = ENNReal.ofReal (β - α) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have hhi : volume (Ioc (1 - β) (1 - α)) = ENNReal.ofReal (β - α) := by
      rw [Real.volume_Ioc]; congr 1; ring
    exact le_antisymm ((measure_mono hsup).trans hhi.le) (hlo.ge.trans (measure_mono hsub))
  · exact measurableSet_Ioo

private lemma unif01_Iic_measure {c : ℝ} (_h0 : 0 ≤ c) (h1 : c ≤ 1) :
    unif01 {v : ℝ | v ≤ c} = ENNReal.ofReal c := by
  unfold unif01
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have hsub : Ioo (0 : ℝ) c ⊆ {v : ℝ | v ≤ c} ∩ Ioo 0 1 := by
    intro v ⟨hv1, hv2⟩; exact ⟨hv2.le, hv1, lt_of_lt_of_le hv2 h1⟩
  have hsup : {v : ℝ | v ≤ c} ∩ Ioo 0 1 ⊆ Ioc (0 : ℝ) c := by
    intro v ⟨hv1, hv2, _⟩; exact ⟨hv2, hv1⟩
  have hlo : volume (Ioo (0 : ℝ) c) = ENNReal.ofReal c := by rw [Real.volume_Ioo, sub_zero]
  have hhi : volume (Ioc (0 : ℝ) c) = ENNReal.ofReal c := by rw [Real.volume_Ioc, sub_zero]
  exact le_antisymm ((measure_mono hsup).trans hhi.le) (hlo.ge.trans (measure_mono hsub))

private lemma unifPair_compl_Ioo_eq_zero : unifPair ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ) = 0 := by
  rw [measure_compl (measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _), measure_univ]
  unfold unifPair unif01
  rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
  norm_num

private lemma unifPair_map_discStep {r a : ℕ} (hr : 1 ≤ r) (hra : r < a) :
    unifPair.map (discStep (r, a)) = recordKernel (r, a) := by
  -- Discrete measures on `ℕ × ℕ` are determined by singletons.
  have hsing : ∀ w : ℕ × ℕ,
      (unifPair.map (discStep (r, a))) {w} = recordKernel (r, a) {w} := by
    intro ⟨r', a'⟩
    rw [Measure.map_apply (measurable_discStep (r, a)) (MeasurableSet.singleton _),
      recordKernel_apply_singleton hr hra]
    by_cases hvalid : r < r' ∧ r' ≤ a ∧ a < a'
    · rcases hvalid with ⟨hrr', hr'a, haa'⟩
      let y := a' - a
      have hy1 : 1 ≤ y := by omega
      have ha'_eq : a' = a + y := by omega
      -- Rewrite preimage on `Ioo 0 1 ×ˢ Ioo 0 1` as a product rectangle
      have hae : unifPair (discStep (r, a) ⁻¹' {(r', a')}) =
          unifPair ({u : ℝ | rankTail r a (r' - r + 1) ≤ 1 - u ∧ 1 - u < rankTail r a (r' - r)} ×ˢ
            {v : ℝ | arrivalTail a r' (y + 1) < v ∧ v ≤ arrivalTail a r' y}) := by
        refine measure_congr ?_
        filter_upwards [ae_iff.mpr unifPair_compl_Ioo_eq_zero] with ⟨u, v⟩ ⟨hu, hv⟩
        simp only [mem_preimage, mem_singleton_iff, discStep, Prod.mk.injEq, mem_prod,
          mem_ofPred_eq]
        dsimp only at hu hv ⊢
        constructor
        · intro ⟨hr_eq, ha_eq⟩
          have hr_iff := (rQuant_eq_iff hr hrr' hr'a hu).mp hr_eq
          rw [hr_eq] at ha_eq
          have hy_eq : yQuant a r' v = y := by omega
          have hy_ge : v ≤ arrivalTail a r' y :=
            (yQuant_ge_iff (by omega) hy1 hv).mp hy_eq.ge
          have hy_lt : arrivalTail a r' (y + 1) < v := by
            by_contra hnot; push Not at hnot
            have := (yQuant_ge_iff (by omega) (by omega) hv).mpr hnot
            omega
          exact ⟨hr_iff, hy_lt, hy_ge⟩
        · intro ⟨hr_iff, hy_lt, hy_ge⟩
          have hr_eq := (rQuant_eq_iff hr hrr' hr'a hu).mpr hr_iff
          refine ⟨hr_eq, ?_⟩
          rw [hr_eq]
          have h1 := (yQuant_ge_iff (by omega) hy1 hv).mpr hy_ge
          have h2 : ¬ y + 1 ≤ yQuant a r' v := by
            intro h; have := (yQuant_ge_iff (by omega) (by omega) hv).mp h; linarith
          omega
      rw [hae, unifPair, Measure.prod_prod]
      have h1 : unif01 {u : ℝ | rankTail r a (r' - r + 1) ≤ 1 - u ∧ 1 - u < rankTail r a (r' - r)} =
          ENNReal.ofReal (rankTail r a (r' - r) - rankTail r a (r' - r + 1)) :=
        unif01_Ioo_sub_measure (rankTail_nonneg _ _ _)
          (rankTail_antitone hr hra (Nat.le_succ _)) (rankTail_le_one hr hra _)
      have h2 : unif01 {v : ℝ | arrivalTail a r' (y + 1) < v ∧ v ≤ arrivalTail a r' y} =
          ENNReal.ofReal (arrivalTail a r' y - arrivalTail a r' (y + 1)) := by
        have hdiff : {v : ℝ | arrivalTail a r' (y + 1) < v ∧ v ≤ arrivalTail a r' y} =
            {v : ℝ | v ≤ arrivalTail a r' y} \ {v : ℝ | v ≤ arrivalTail a r' (y + 1)} := by
          ext v; simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]; exact and_comm
        have hsub : {v : ℝ | v ≤ arrivalTail a r' (y + 1)} ⊆ {v : ℝ | v ≤ arrivalTail a r' y} := by
          intro v hv
          have hle : arrivalTail a r' (y + 1) ≤ arrivalTail a r' y := by
            have := arrivalTail_sub_succ (a := a) (r' := r') (y := y) (by omega) (by omega)
            have hpos : 0 ≤ (a + (r' : ℝ)) / ((a + (r' : ℝ) + y - 1) * (a + (r' : ℝ) + y)) := by
              have : (1 : ℝ) ≤ y := by exact_mod_cast hy1
              have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
              have : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
              have : 0 < (a : ℝ) + (r' : ℝ) + (y : ℝ) - 1 := by linarith
              positivity
            linarith
          exact le_trans hv hle
        rw [hdiff, measure_sdiff hsub
          (measurableSet_le measurable_id measurable_const).nullMeasurableSet
          (measure_ne_top _ _)]
        have hle_a1 : 0 ≤ arrivalTail a r' y ∧ arrivalTail a r' y ≤ 1 := by
          unfold arrivalTail
          have hy0 : y ≠ 0 := by omega
          simp only [hy0, ↓reduceIte]
          have : (1 : ℝ) ≤ y := by exact_mod_cast hy1
          have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
          have : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
          have hden : 0 < (a : ℝ) + (r' : ℝ) + (y : ℝ) - 1 := by linarith
          exact ⟨by positivity, (div_le_one hden).mpr (by linarith)⟩
        have hle_a2 : 0 ≤ arrivalTail a r' (y + 1) ∧ arrivalTail a r' (y + 1) ≤ 1 := by
          unfold arrivalTail
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
          have : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ y := Nat.cast_nonneg _
          have hden : 0 < (a : ℝ) + (r' : ℝ) + ((y + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
          exact ⟨by positivity, (div_le_one hden).mpr (by push_cast; linarith)⟩
        rw [unif01_Iic_measure hle_a1.1 hle_a1.2, unif01_Iic_measure hle_a2.1 hle_a2.2,
          ← ENNReal.ofReal_sub _ hle_a2.1]
      rw [h1, h2, rankTail_sub_succ hr hrr' hr'a,
        arrivalTail_sub_succ (a := a) (r' := r') (y := y) (by omega) (by omega),
        ← ENNReal.ofReal_mul (mul_nonneg (rankTail_nonneg _ _ _) (by positivity))]
      simp only [recordStepPMF, hrr', hr'a, haa', and_self, ↓reduceIte]
      congr 1
      have har_ne : (a : ℝ) + (r' : ℝ) ≠ 0 := by
        have : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
        positivity
      have ha'_cast : (a' : ℝ) = (a : ℝ) + (y : ℝ) := by exact_mod_cast ha'_eq
      rw [ha'_cast]
      field_simp [har_ne]
      ring
    · simp only [recordStepPMF, hvalid, ↓reduceIte]
      refine measure_mono_null (fun ⟨u, v⟩ hmem => ?_) unifPair_compl_Ioo_eq_zero
      intro ⟨hu, hv⟩
      simp only [mem_preimage, mem_singleton_iff, discStep, Prod.mk.injEq] at hmem
      dsimp only at hu hv hmem
      have hb := rQuant_bounds hr hra hu
      have hy_pos : 1 ≤ yQuant a (rQuant r a u) v := by unfold yQuant; omega
      exact hvalid ⟨by omega, by omega, by omega⟩
  ext S _
  have hS : S = ⋃ w ∈ S, ({w} : Set (ℕ × ℕ)) := (biUnion_of_singleton S).symm
  conv_lhs => rw [hS]
  conv_rhs => rw [hS]
  rw [measure_biUnion (Set.to_countable S) (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
      (fun _ _ => MeasurableSet.singleton _),
    measure_biUnion (Set.to_countable S) (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
      (fun _ _ => MeasurableSet.singleton _)]
  exact tsum_congr fun w => hsing w

private lemma unif01_map_neg_log_one_sub :
    unif01.map (fun u : ℝ => -Real.log (1 - u)) = expMeasure 1 := by
  have hm : Measurable (fun u : ℝ => -Real.log (1 - u)) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg
  have hprob : IsProbabilityMeasure (unif01.map (fun u : ℝ => -Real.log (1 - u))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  have hcompl_eq : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      μ (Iic t) = 1 - μ (Ioi t) := fun μ _ => by
    have : Iic t = (Ioi t)ᶜ := Set.compl_Ioi.symm
    rw [this, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]
  rw [hcompl_eq (unif01.map (fun u : ℝ => -Real.log (1 - u))), hcompl_eq (expMeasure 1)]
  congr 1
  rw [Measure.map_apply hm measurableSet_Ioi]
  by_cases ht : t < 0
  · have h1 : unif01 ((fun u : ℝ => -Real.log (1 - u)) ⁻¹' Ioi t) = 1 := by
      unfold unif01
      rw [Measure.restrict_apply' measurableSet_Ioo]
      have heq : (fun u : ℝ => -Real.log (1 - u)) ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, and_iff_right_iff_imp]
        intro ⟨hu0, hu1⟩
        have hlog : Real.log (1 - u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
        linarith
      rw [heq, Real.volume_Ioo]; norm_num
    have h2 : expMeasure 1 (Ioi t) = 1 := by
      have hsupp : expMeasure 1 (Ioi (0 : ℝ)) = 1 := by
        simpa [Real.exp_zero] using expMeasure_one_Ioi le_rfl
      exact le_antisymm (prob_le_one) (hsupp.ge.trans (measure_mono (Ioi_subset_Ioi ht.le)))
    rw [h1, h2]
  · push Not at ht
    have h1 : unif01 ((fun u : ℝ => -Real.log (1 - u)) ⁻¹' Ioi t) =
        ENNReal.ofReal (Real.exp (-t)) := by
      unfold unif01
      rw [Measure.restrict_apply' measurableSet_Ioo]
      have heq : (fun u : ℝ => -Real.log (1 - u)) ⁻¹' Ioi t ∩ Ioo (0 : ℝ) 1 =
          Ioo (1 - Real.exp (-t)) 1 := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
        constructor
        · intro ⟨hlt, hu0, hu1⟩
          have hlog : Real.log (1 - u) < -t := by linarith
          have hexp : 1 - u < Real.exp (-t) := by
            rw [← Real.exp_log (by linarith : 0 < 1 - u)]
            exact Real.exp_lt_exp.mpr hlog
          exact ⟨by linarith, hu1⟩
        · intro ⟨hu1, hu2⟩
          have hpos : 0 < 1 - u := by linarith
          have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hlog : Real.log (1 - u) < -t := by
            rw [← Real.log_exp (-t)]
            exact Real.log_lt_log hpos (by linarith)
          exact ⟨by linarith, by linarith, hu2⟩
      rw [heq, Real.volume_Ioo]; congr 1; ring
    have h2 : expMeasure 1 (Ioi t) = ENNReal.ofReal (Real.exp (-t)) :=
      expMeasure_one_Ioi ht
    rw [h1, h2]

private lemma unifPair_map_limStep (x : ℝ) :
    unifPair.map (limStep x) = limitStepKernel x := by
  have hm_log : Measurable (fun u : ℝ => -Real.log (1 - u)) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg
  have hm1 : Measurable (fun uv : ℝ × ℝ => (-Real.log (1 - uv.1), uv.2)) :=
    (hm_log.comp measurable_fst).prodMk measurable_snd
  have hm2 : Measurable (fun p : ℝ × ℝ => ((x + p.1) * p.2, p.2)) :=
    ((measurable_const.add measurable_fst).mul measurable_snd).prodMk measurable_snd
  have hcomp : limStep x = (fun p : ℝ × ℝ => ((x + p.1) * p.2, p.2)) ∘
      (fun uv : ℝ × ℝ => (-Real.log (1 - uv.1), uv.2)) := rfl
  have hmap1 : unifPair.map (fun uv : ℝ × ℝ => (-Real.log (1 - uv.1), uv.2)) = innovLaw := by
    unfold unifPair innovLaw
    have hf : (fun uv : ℝ × ℝ => (-Real.log (1 - uv.1), uv.2)) =
        Prod.map (fun u : ℝ => -Real.log (1 - u)) id := rfl
    rw [hf, ← Measure.map_prod_map _ _ hm_log measurable_id,
      unif01_map_neg_log_one_sub, Measure.map_id]
  rw [hcomp, ← Measure.map_map hm2 hm1, hmap1]
  ext S hS
  rw [Measure.map_apply hm2 hS, limitStepKernel_apply x hS]
  rfl

/-! #### Sharp quantitative one-step coupling bounds -/

private lemma exp_neg_le_one_sub {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-t - 2 * t ^ 2) ≤ 1 - t := by
  have h1 : (1 : ℝ) ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by
    have : (1 - t) * (1 + t + 2 * t ^ 2) = 1 + t ^ 2 * (1 - 2 * t) := by ring
    rw [this]; nlinarith
  have h2 : 1 + t + 2 * t ^ 2 ≤ Real.exp (t + 2 * t ^ 2) := by
    linarith [Real.add_one_le_exp (t + 2 * t ^ 2)]
  have h3 : (1 : ℝ) ≤ (1 - t) * Real.exp (t + 2 * t ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  calc Real.exp (-t - 2 * t ^ 2)
      = 1 * Real.exp (-t - 2 * t ^ 2) := (one_mul _).symm
    _ ≤ ((1 - t) * Real.exp (t + 2 * t ^ 2)) * Real.exp (-t - 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = (1 - t) * (Real.exp (t + 2 * t ^ 2) * Real.exp (-t - 2 * t ^ 2)) := by ring
    _ = 1 - t := by rw [← Real.exp_add]; simp

private lemma rankTail_le_exp_sharp {r a x : ℕ} {B : ℝ} (hr : 1 ≤ r) (hra : r < a)
    (hx1 : 1 ≤ x) (hx2 : x ≤ a - r) (hB : 0 < B) (hbound : ((r + x : ℕ) : ℝ) ≤ B * Real.sqrt a) :
    rankTail r a x ≤
      Real.exp (-((((r + x - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) /
        ((a : ℝ) * (1 + B / Real.sqrt a)))) := by
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add, add_tsub_cancel_right, sub_self, zero_div, neg_zero, Real.exp_zero]
      rw [rankTail_one hra]
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ a - r := by omega
      have hbk : ((r + k : ℕ) : ℝ) ≤ B * Real.sqrt a :=
        le_trans (by exact_mod_cast (show r + k ≤ r + (k + 1) by omega)) hbound
      rw [rankTail_step_mul hr hra hk1 hk2]
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      have hden_le : (a : ℝ) + ((r + k : ℕ) : ℝ) ≤ (a : ℝ) * (1 + B / Real.sqrt a) := by
        have : (a : ℝ) * (1 + B / Real.sqrt a) = (a : ℝ) + B * Real.sqrt a := by
          have hsq : Real.sqrt a * Real.sqrt a = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
          field_simp [hsq_pos.ne']
          nlinarith
        linarith
      have hden_pos : 0 < (a : ℝ) * (1 + B / Real.sqrt a) := by positivity
      have hfactor : 1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ)) ≤
          Real.exp (-(2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) * (1 + B / Real.sqrt a)))) := by
        have hdiv : 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) * (1 + B / Real.sqrt a)) ≤
            2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        calc 1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ))
            ≤ 1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) * (1 + B / Real.sqrt a)) := by linarith
          _ ≤ Real.exp (-(2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) * (1 + B / Real.sqrt a)))) := by
              linarith [Real.add_one_le_exp
                (-(2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) * (1 + B / Real.sqrt a))))]
      have hfactor_nn : 0 ≤ 1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ)) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact_mod_cast (show 2 * (r + k) ≤ a + (r + k) by omega)
      calc rankTail r a k * (1 - 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ)))
          ≤ Real.exp (-((((r + k - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) /
                ((a : ℝ) * (1 + B / Real.sqrt a)))) *
              Real.exp (-(2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) * (1 + B / Real.sqrt a)))) :=
            mul_le_mul (ih hk1 hk2 hbk) hfactor hfactor_nn (Real.exp_nonneg _)
        _ = Real.exp (-((((r + k - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) /
                ((a : ℝ) * (1 + B / Real.sqrt a))) +
              -(2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) * (1 + B / Real.sqrt a)))) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (-((((r + (k + 1) - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) /
              ((a : ℝ) * (1 + B / Real.sqrt a)))) := by
            apply Real.exp_le_exp.mpr
            have hc1 : ((r + k - 1 : ℕ) : ℝ) = (r : ℝ) + k - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hc2 : ((r + (k + 1) - 1 : ℕ) : ℝ) = (r : ℝ) + k := by
              rw [show r + (k + 1) - 1 = r + k by omega]; push_cast; ring
            rw [hc1, hc2]
            have hnum : ((r : ℝ) + k) ^ 2 - (r : ℝ) ^ 2 ≤
                ((r : ℝ) + k - 1) ^ 2 - (r : ℝ) ^ 2 + 2 * ((r : ℝ) + k) := by nlinarith
            have hdiv : (((r : ℝ) + k) ^ 2 - (r : ℝ) ^ 2) / ((a : ℝ) * (1 + B / Real.sqrt a)) ≤
                (((r : ℝ) + k - 1) ^ 2 - (r : ℝ) ^ 2) / ((a : ℝ) * (1 + B / Real.sqrt a)) +
                  2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) * (1 + B / Real.sqrt a)) := by
              rw [← add_div]; push_cast
              exact div_le_div_of_nonneg_right hnum hden_pos.le
            linarith

private lemma exp_le_rankTail_sharp {r a x : ℕ} {B : ℝ} (hr : 1 ≤ r) (hra : r < a)
    (hx1 : 1 ≤ x) (hx2 : x ≤ a - r) (hB : 0 < B) (hbound : ((r + x : ℕ) : ℝ) ≤ B * Real.sqrt a)
    (hsmall : 4 * B ≤ Real.sqrt a) :
    Real.exp (-((((r + x : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a)) ≤
      rankTail r a x := by
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [rankTail_one hra]
      refine Real.exp_le_one_iff.mpr ?_
      have hsq : (r : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [show (0 : ℝ) ≤ r by positivity]
      have h1 : 0 ≤ (((r + 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ) :=
        div_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ 1 + 4 * B / Real.sqrt a := by positivity
      nlinarith
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ a - r := by omega
      have hbk : ((r + k : ℕ) : ℝ) ≤ B * Real.sqrt a :=
        le_trans (by exact_mod_cast (show r + k ≤ r + (k + 1) by omega)) hbound
      rw [rankTail_step_mul hr hra hk1 hk2]
      have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
      set t : ℝ := 2 * ((r + k : ℕ) : ℝ) / ((a : ℝ) + ((r + k : ℕ) : ℝ))
      have ht0 : 0 ≤ t := by positivity
      have ht_le : t ≤ 2 * ((r + k : ℕ) : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) ha_pos
          (by linarith [show (0 : ℝ) ≤ ((r + k : ℕ) : ℝ) by positivity])
      have ht_le_B : t ≤ 2 * B / Real.sqrt a := by
        calc t ≤ 2 * ((r + k : ℕ) : ℝ) / (a : ℝ) := ht_le
          _ ≤ 2 * (B * Real.sqrt a) / (a : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) ha_pos.le
          _ = 2 * B / Real.sqrt a := by
              have hsq : Real.sqrt a * Real.sqrt a = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
              field_simp [hsq_pos.ne', ha_pos.ne']
              linarith
      have ht_half : t ≤ 1 / 2 := by
        calc t ≤ 2 * B / Real.sqrt a := ht_le_B
          _ ≤ 1 / 2 := by rw [div_le_iff₀ hsq_pos]; linarith
      have hfactor : Real.exp (-(2 * ((r + k : ℕ) : ℝ) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a)) ≤
          1 - t := by
        have hstep1 : t + 2 * t ^ 2 ≤
            (2 * ((r + k : ℕ) : ℝ) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a) := by
          have : t + 2 * t ^ 2 = t * (1 + 2 * t) := by ring
          have h2t : 2 * t ≤ 4 * B / Real.sqrt a := by
            calc 2 * t ≤ 2 * (2 * B / Real.sqrt a) := by linarith [ht_le_B]
              _ = 4 * B / Real.sqrt a := by ring
          rw [this]
          exact mul_le_mul ht_le (by linarith) (by positivity) (by positivity)
        calc Real.exp (-(2 * ((r + k : ℕ) : ℝ) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a))
            ≤ Real.exp (-t - 2 * t ^ 2) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 - t := exp_neg_le_one_sub ht0 ht_half
      calc Real.exp (-((((r + (k + 1) : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) *
              (1 + 4 * B / Real.sqrt a))
          ≤ Real.exp (-((((r + k : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) *
                (1 + 4 * B / Real.sqrt a) +
              (-(2 * ((r + k : ℕ) : ℝ) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a))) := by
            apply Real.exp_le_exp.mpr
            have hnum : (((r + k : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) + 2 * ((r + k : ℕ) : ℝ) ≤
                ((r + (k + 1) : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2 := by
              push_cast; nlinarith
            have hdiv : ((((r + k : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) +
                2 * ((r + k : ℕ) : ℝ) / (a : ℝ) ≤
                (((r + (k + 1) : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ) := by
              rw [← add_div]; exact div_le_div_of_nonneg_right hnum ha_pos.le
            have hpos : 0 ≤ 1 + 4 * B / Real.sqrt a := by positivity
            nlinarith
        _ = Real.exp (-((((r + k : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) *
                (1 + 4 * B / Real.sqrt a)) *
              Real.exp (-(2 * ((r + k : ℕ) : ℝ) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a)) :=
            Real.exp_add _ _
        _ ≤ rankTail r a k * (1 - t) :=
            mul_le_mul (ih hk1 hk2 hbk) hfactor (Real.exp_nonneg _) (rankTail_nonneg _ _ _)

private lemma arrival_ratio_close {a r' : ℕ} {v : ℝ} (ha : 1 ≤ a) (hv : v ∈ Ioo (0 : ℝ) 1) :
    |((a : ℝ) / ((a + yQuant a r' v : ℕ) : ℝ)) - v| ≤ ((r' : ℝ) + 1) / (a : ℝ) := by
  have hv_pos : 0 < v := hv.1
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have harg_nn : 0 ≤ ((a + r' : ℕ) : ℝ) * (1 / v - 1) := by
    refine mul_nonneg (by positivity) ?_
    rw [sub_nonneg, one_le_div hv_pos]; exact hv.2.le
  have hy_ge : ((a + r' : ℕ) : ℝ) * (1 / v - 1) ≤ (yQuant a r' v : ℝ) := by
    unfold yQuant
    have h1 := Nat.lt_floor_add_one (((a + r' : ℕ) : ℝ) * (1 / v - 1))
    push_cast at h1 ⊢; linarith
  have hy_le : (yQuant a r' v : ℝ) ≤ ((a + r' : ℕ) : ℝ) * (1 / v - 1) + 1 := by
    unfold yQuant
    have h1 := Nat.floor_le harg_nn
    push_cast at h1 ⊢; linarith
  have hden_ge : (a : ℝ) / v ≤ ((a + yQuant a r' v : ℕ) : ℝ) := by
    push_cast
    have : ((a : ℝ) + (r' : ℝ)) * (1 / v - 1) = (a : ℝ) / v - (a : ℝ) + (r' : ℝ) * (1 / v - 1) := by
      field_simp [hv_pos.ne']
    have hr_nn : 0 ≤ (r' : ℝ) * (1 / v - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (by rw [sub_nonneg, one_le_div hv_pos]; exact hv.2.le)
    rw [Nat.cast_add] at hy_ge
    linarith
  have hden_le : ((a + yQuant a r' v : ℕ) : ℝ) ≤ ((a : ℝ) + (r' : ℝ) + 1) / v := by
    push_cast
    rw [Nat.cast_add] at hy_le
    have h1 : (a : ℝ) + ((a : ℝ) + (r' : ℝ)) * (1 / v - 1) + 1 =
        ((a : ℝ) + (r' : ℝ)) / v - (r' : ℝ) + 1 := by
      field_simp [hv_pos.ne']; ring
    have h2 : (1 : ℝ) ≤ 1 / v := by rw [one_le_div hv_pos]; exact hv.2.le
    have h3 : ((a : ℝ) + (r' : ℝ)) / v - (r' : ℝ) + 1 ≤ ((a : ℝ) + (r' : ℝ) + 1) / v := by
      have heq : ((a : ℝ) + (r' : ℝ) + 1) / v = ((a : ℝ) + (r' : ℝ)) / v + 1 / v := by ring
      rw [heq]; linarith [show (0 : ℝ) ≤ (r' : ℝ) by positivity]
    linarith
  have hden_pos : (0 : ℝ) < ((a + yQuant a r' v : ℕ) : ℝ) := by positivity
  have hupper : (a : ℝ) / ((a + yQuant a r' v : ℕ) : ℝ) ≤ v := by
    rw [div_le_iff₀ hden_pos]
    have := mul_le_mul_of_nonneg_left hden_ge hv_pos.le
    rw [mul_div_cancel₀ _ hv_pos.ne'] at this
    linarith
  have hlower : v - ((r' : ℝ) + 1) / (a : ℝ) ≤ (a : ℝ) / ((a + yQuant a r' v : ℕ) : ℝ) := by
    have h1 : v * (a : ℝ) / ((a : ℝ) + (r' : ℝ) + 1) ≤ (a : ℝ) / ((a + yQuant a r' v : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have := mul_le_mul_of_nonneg_left hden_le hv_pos.le
      rw [mul_div_cancel₀ _ hv_pos.ne'] at this
      nlinarith
    have h2 : v - v * (a : ℝ) / ((a : ℝ) + (r' : ℝ) + 1) ≤ ((r' : ℝ) + 1) / (a : ℝ) := by
      have har1 : (a : ℝ) + (r' : ℝ) + 1 ≠ 0 := by positivity
      have hdiff : v - v * (a : ℝ) / ((a : ℝ) + (r' : ℝ) + 1) =
          v * ((r' : ℝ) + 1) / ((a : ℝ) + (r' : ℝ) + 1) := by field_simp [har1]; ring
      rw [hdiff]
      calc v * ((r' : ℝ) + 1) / ((a : ℝ) + (r' : ℝ) + 1)
          ≤ 1 * ((r' : ℝ) + 1) / (a : ℝ) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hv.2.le (by positivity))
              ha_pos (by linarith [show (0 : ℝ) ≤ (r' : ℝ) by positivity])
        _ = ((r' : ℝ) + 1) / (a : ℝ) := by ring
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ ((r' : ℝ) + 1) / (a : ℝ) by positivity]⟩

private lemma rQuant_sq_close {r a : ℕ} {K M B u : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hB_pos : 0 < B) (hB_ge2 : 2 ≤ B) (hB_sq : 2 * (K + 1 + M) + 4 ≤ (B - 1) ^ 2)
    (hr : 1 ≤ r) (hra : r < a) (h4B : 4 * B ≤ Real.sqrt a) (_hsq4 : 4 ≤ Real.sqrt a)
    (hr2_le : (r : ℝ) ^ 2 / (a : ℝ) ≤ K + 1) (hu : u ∈ Ioo (0 : ℝ) 1)
    (huM : -Real.log (1 - u) ≤ M) :
    let r' := rQuant r a u
    (r' : ℝ) ≤ B * Real.sqrt a ∧
    |((r' : ℝ) ^ 2 / (a : ℝ)) - ((r : ℝ) ^ 2 / (a : ℝ) + (-Real.log (1 - u)))| ≤
      (4 * B * M + 2 * B + 1) / Real.sqrt a := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have h1_le_sq : 1 ≤ Real.sqrt a := by linarith
  have ha_sq : Real.sqrt a * Real.sqrt a = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
  set r' : ℕ := rQuant r a u
  set X : ℝ := -Real.log (1 - u)
  have hX0 : 0 ≤ X := by
    simp only [X, neg_nonneg]
    exact Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])
  have hr'_b := rQuant_bounds hr hra hu
  -- First show `r' ≤ B * √a` using `rankTail_le_exp_half`!
  have hr'_le_B : (r' : ℝ) ≤ B * Real.sqrt a := by
    by_cases h1 : r' = r + 1
    · have hr_le : (r : ℝ) ≤ Real.sqrt ((K + 1) * (a : ℝ)) := by
        have : (r : ℝ) ^ 2 ≤ (K + 1) * (a : ℝ) := (div_le_iff₀ ha_pos).mp hr2_le
        calc (r : ℝ) = Real.sqrt ((r : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg r)).symm
          _ ≤ Real.sqrt ((K + 1) * (a : ℝ)) := Real.sqrt_le_sqrt this
      have hsq_le : Real.sqrt ((K + 1) * (a : ℝ)) ≤ (B - 1) * Real.sqrt a := by
        rw [Real.sqrt_mul (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ hsq_pos.le
        have : K + 1 ≤ (B - 1) ^ 2 := by linarith
        calc Real.sqrt (K + 1) ≤ Real.sqrt ((B - 1) ^ 2) := Real.sqrt_le_sqrt this
          _ = B - 1 := Real.sqrt_sq (by linarith [hB_ge2])
      rw [h1]; push_cast; linarith
    · have hlt : 1 - u < rankTail r a (r' - r) :=
        ((rQuant_eq_iff hr hr'_b.1 hr'_b.2 hu).mp rfl).2
      have hrt_le := rankTail_le_exp_half hr hra (by omega : 1 ≤ r' - r) (by omega : r' - r ≤ a - r)
      have hexp_lt : Real.exp (-X) <
          Real.exp (-((((r + (r' - r) - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ)))) := by
        have h1u : 1 - u = Real.exp (-X) := by
          simp only [X, neg_neg, Real.exp_log (by linarith [hu.2] : 0 < 1 - u)]
        rw [← h1u]
        exact lt_of_lt_of_le hlt hrt_le
      have hexp_le := (Real.exp_lt_exp.mp hexp_lt).le
      have hsub : r + (r' - r) - 1 = r' - 1 := by omega
      rw [hsub] at hexp_le
      have hsq_r' : ((r' - 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (K + 1 + M)) * (a : ℝ) := by
        have h1' : (((r' - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (2 * (a : ℝ)) ≤ X := by linarith
        have h2' : ((r' - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2 ≤ 2 * X * (a : ℝ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (a : ℝ))).mp h1'
          linarith
        have hr2' : (r : ℝ) ^ 2 ≤ (K + 1) * (a : ℝ) := (div_le_iff₀ ha_pos).mp hr2_le
        nlinarith
      have hr'1_le : ((r' - 1 : ℕ) : ℝ) ≤ (B - 1) * Real.sqrt a := by
        have hsq2 : ((r' - 1 : ℕ) : ℝ) ^ 2 ≤ ((B - 1) * Real.sqrt a) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ha_pos.le]
          nlinarith
        calc ((r' - 1 : ℕ) : ℝ) = Real.sqrt (((r' - 1 : ℕ) : ℝ) ^ 2) :=
              (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (((B - 1) * Real.sqrt a) ^ 2) := Real.sqrt_le_sqrt hsq2
          _ = (B - 1) * Real.sqrt a := Real.sqrt_sq (by nlinarith)
      have hcast : ((r' - 1 : ℕ) : ℝ) = (r' : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast] at hr'1_le
      linarith
  -- Bound `|(r')^2 / a - (r^2 / a + X)|` via `rankTail_le_exp_sharp` and `exp_le_rankTail_sharp`
  have hupper_r' : ((r' : ℝ) ^ 2 / (a : ℝ)) - ((r : ℝ) ^ 2 / (a : ℝ) + X) ≤
      (B * M + 2 * B + 1) / Real.sqrt a := by
    have hlt : 1 - u < rankTail r a (r' - r) :=
      ((rQuant_eq_iff hr hr'_b.1 hr'_b.2 hu).mp rfl).2
    have hrt_le := rankTail_le_exp_sharp hr hra (x := r' - r) (B := B) (by omega) (by omega) hB_pos
      (by rwa [show r + (r' - r) = r' by omega])
    have h1u : 1 - u = Real.exp (-X) := by
      simp only [X, neg_neg, Real.exp_log (by linarith [hu.2] : 0 < 1 - u)]
    rw [h1u] at hlt
    have hexp_le := (Real.exp_lt_exp.mp (lt_of_lt_of_le hlt hrt_le)).le
    have hsub : r + (r' - r) - 1 = r' - 1 := by omega
    rw [hsub] at hexp_le
    have hdiv_le : (((r' - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ) ≤
        X * (1 + B / Real.sqrt a) := by
      have h1' :
          (((r' - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) / ((a : ℝ) * (1 + B / Real.sqrt a)) ≤ X := by
        linarith
      rw [div_mul_eq_div_div, div_le_iff₀ (by positivity)] at h1'
      exact h1'
    have hcast : ((r' - 1 : ℕ) : ℝ) = (r' : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hdiv_le
    have hdiff_sq : (r' : ℝ) ^ 2 / (a : ℝ) - ((r' : ℝ) - 1) ^ 2 / (a : ℝ) ≤
        (2 * B + 1) / Real.sqrt a := by
      have heq : (r' : ℝ) ^ 2 / (a : ℝ) - ((r' : ℝ) - 1) ^ 2 / (a : ℝ) =
          (2 * (r' : ℝ) - 1) / (a : ℝ) := by ring
      rw [heq]
      calc (2 * (r' : ℝ) - 1) / (a : ℝ)
          ≤ (2 * (B * Real.sqrt a) + Real.sqrt a) / (a : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) ha_pos.le
        _ = ((2 * B + 1) * Real.sqrt a) / (Real.sqrt a * Real.sqrt a) := by rw [ha_sq]; ring
        _ = (2 * B + 1) / Real.sqrt a := mul_div_mul_right (2 * B + 1) (Real.sqrt a) hsq_pos.ne'
    have hXM : X * (B / Real.sqrt a) ≤ B * M / Real.sqrt a := by
      have : X * (B / Real.sqrt a) = B * X / Real.sqrt a := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huM hB_pos.le) hsq_pos.le
    have hsub_div : (((r' : ℝ) - 1) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ) =
        ((r' : ℝ) - 1) ^ 2 / (a : ℝ) - (r : ℝ) ^ 2 / (a : ℝ) := sub_div _ _ _
    rw [hsub_div] at hdiv_le
    have hsplit_bm : (B * M + 2 * B + 1) / Real.sqrt a =
        B * M / Real.sqrt a + (2 * B + 1) / Real.sqrt a := by ring
    rw [hsplit_bm]
    have h1' : ((r' : ℝ) - 1) ^ 2 / (a : ℝ) - ((r : ℝ) ^ 2 / (a : ℝ) + X) ≤
        B * M / Real.sqrt a := by
      have : X * (1 + B / Real.sqrt a) = X + X * (B / Real.sqrt a) := by ring
      linarith [hdiv_le, hXM, this]
    linarith [h1', hdiff_sq]
  have hlower_r' : ((r : ℝ) ^ 2 / (a : ℝ) + X) - ((r' : ℝ) ^ 2 / (a : ℝ)) ≤
      (4 * B * M + 2 * B + 1) / Real.sqrt a := by
    have hge : rankTail r a (r' - r + 1) ≤ 1 - u :=
      ((rQuant_eq_iff hr hr'_b.1 hr'_b.2 hu).mp rfl).1
    have h1u : 1 - u = Real.exp (-X) := by
      simp only [X, neg_neg, Real.exp_log (by linarith [hu.2] : 0 < 1 - u)]
    rw [h1u] at hge
    have hr'_lt_a : r' < a := by
      have : (r' : ℝ) < (a : ℝ) := by
        calc (r' : ℝ) ≤ B * Real.sqrt a := hr'_le_B
          _ < Real.sqrt a * Real.sqrt a :=
            mul_lt_mul_of_pos_right (by linarith [h4B, hB_pos]) hsq_pos
          _ = (a : ℝ) := ha_sq
      exact_mod_cast this
    have hrt_ge_prev := exp_le_rankTail_sharp hr hra (x := r' - r) (B := B)
      (by omega) (by omega) hB_pos (by rwa [show r + (r' - r) = r' by omega]) h4B
    have hstep := rankTail_step_mul hr hra (x := r' - r) (by omega) (by omega)
    rw [show r + (r' - r) = r' by omega] at hrt_ge_prev hstep
    have hfac_ge : Real.exp (-(2 * (r' : ℝ) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a)) ≤
        1 - 2 * (r' : ℝ) / ((a : ℝ) + (r' : ℝ)) := by
      set t := 2 * (r' : ℝ) / ((a : ℝ) + (r' : ℝ))
      have ht0 : 0 ≤ t := by positivity
      have ht_le : t ≤ 2 * (r' : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) ha_pos
          (by linarith [show (0 : ℝ) ≤ r' by positivity])
      have ht_B : t ≤ 2 * B / Real.sqrt a := by
        calc t ≤ 2 * (r' : ℝ) / (a : ℝ) := ht_le
          _ ≤ 2 * (B * Real.sqrt a) / (a : ℝ) := div_le_div_of_nonneg_right (by linarith) ha_pos.le
          _ = (2 * B * Real.sqrt a) / (Real.sqrt a * Real.sqrt a) := by rw [ha_sq]; ring
          _ = 2 * B / Real.sqrt a := mul_div_mul_right (2 * B) (Real.sqrt a) hsq_pos.ne'
      have ht_half : t ≤ 1 / 2 := by
        calc t ≤ 2 * B / Real.sqrt a := ht_B
          _ ≤ 1 / 2 := by rw [div_le_iff₀ hsq_pos]; linarith
      have h1' : t + 2 * t ^ 2 ≤ (2 * (r' : ℝ) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a) := by
        have h2t : 2 * t ≤ 4 * B / Real.sqrt a := by
          calc 2 * t ≤ 2 * (2 * B / Real.sqrt a) := by linarith [ht_B]
            _ = 4 * B / Real.sqrt a := by ring
        have : t + 2 * t ^ 2 = t * (1 + 2 * t) := by ring
        rw [this]; exact mul_le_mul ht_le (by linarith) (by positivity) (by positivity)
      exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_one_sub ht0 ht_half)
    have hcomb : Real.exp ((-(((r' : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) - 2 * (r' : ℝ) / (a : ℝ)) *
        (1 + 4 * B / Real.sqrt a)) ≤ Real.exp (-X) := by
      calc Real.exp ((-(((r' : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) - 2 * (r' : ℝ) / (a : ℝ)) *
              (1 + 4 * B / Real.sqrt a))
          = Real.exp (-(((r' : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a)) *
              Real.exp (-(2 * (r' : ℝ) / (a : ℝ)) * (1 + 4 * B / Real.sqrt a)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ rankTail r a (r' - r) * (1 - 2 * (r' : ℝ) / ((a : ℝ) + (r' : ℝ))) :=
            mul_le_mul hrt_ge_prev hfac_ge (Real.exp_nonneg _) (rankTail_nonneg _ _ _)
        _ = rankTail r a (r' - r + 1) := hstep.symm
        _ ≤ Real.exp (-X) := hge
    have hexp_le := Real.exp_le_exp.mp hcomb
    have h1' : X ≤ ((((r' : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) + 2 * (r' : ℝ) / (a : ℝ)) *
        (1 + 4 * B / Real.sqrt a) := by linarith
    have h2r' : 2 * (r' : ℝ) / (a : ℝ) ≤ 2 * B / Real.sqrt a := by
      calc 2 * (r' : ℝ) / (a : ℝ) ≤ 2 * (B * Real.sqrt a) / (a : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) ha_pos.le
        _ = (2 * B * Real.sqrt a) / (Real.sqrt a * Real.sqrt a) := by rw [ha_sq]; ring
        _ = 2 * B / Real.sqrt a := mul_div_mul_right (2 * B) (Real.sqrt a) hsq_pos.ne'
    have hX_div : X / (1 + 4 * B / Real.sqrt a) ≤
        (((r' : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ)) + 2 * (r' : ℝ) / (a : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr h1'
    have hX_sub : X - X / (1 + 4 * B / Real.sqrt a) ≤ 4 * B * M / Real.sqrt a := by
      have hden : (1 : ℝ) + 4 * B / Real.sqrt a ≠ 0 := by positivity
      have heq : X - X / (1 + 4 * B / Real.sqrt a) =
          X * (4 * B / Real.sqrt a) / (1 + 4 * B / Real.sqrt a) := by field_simp [hden]; ring
      rw [heq]
      calc X * (4 * B / Real.sqrt a) / (1 + 4 * B / Real.sqrt a)
          ≤ X * (4 * B / Real.sqrt a) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one
              (by linarith [show (0 : ℝ) ≤ 4 * B / Real.sqrt a by positivity])
        _ = 4 * B * X / Real.sqrt a := by ring
        _ ≤ 4 * B * M / Real.sqrt a :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huM (by positivity)) hsq_pos.le
    have hsub_div : ((r' : ℝ) ^ 2 - (r : ℝ) ^ 2) / (a : ℝ) =
        (r' : ℝ) ^ 2 / (a : ℝ) - (r : ℝ) ^ 2 / (a : ℝ) := sub_div _ _ _
    rw [hsub_div] at hX_div
    have hsum_eq : (4 * B * M + 2 * B + 1) / Real.sqrt a =
        4 * B * M / Real.sqrt a + 2 * B / Real.sqrt a + 1 / Real.sqrt a := by ring
    linarith [show (0 : ℝ) ≤ 1 / Real.sqrt a by positivity]
  refine ⟨hr'_le_B, ?_⟩
  rw [abs_le]
  have hBM_nn : 0 ≤ B * M := mul_nonneg hB_pos.le hM
  have h1 : (B * M + 2 * B + 1) / Real.sqrt a ≤ (4 * B * M + 2 * B + 1) / Real.sqrt a :=
    div_le_div_of_nonneg_right (by linarith) hsq_pos.le
  exact ⟨by linarith, by linarith⟩

private lemma discStep_close_limStep {K M ε : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ A₀ : ℕ, ∀ {r a : ℕ} {x η_err : ℝ} {uv : ℝ × ℝ},
      1 ≤ r → r < a → A₀ ≤ a → 0 ≤ x → x ≤ K → 0 ≤ η_err → η_err ≤ 1 →
      |(r : ℝ) ^ 2 / (a : ℝ) - x| ≤ η_err →
      uv.1 ∈ Ioo (0 : ℝ) 1 → uv.2 ∈ Ioo (0 : ℝ) 1 → -Real.log (1 - uv.1) ≤ M →
      let z' := discStep (r, a) uv
      let p := limStep x uv
      1 ≤ z'.1 ∧ z'.1 < z'.2 ∧ a < z'.2 ∧
      |((z'.1 : ℝ) ^ 2 / (z'.2 : ℝ)) - p.1| ≤ η_err + ε ∧
      |((a : ℝ) / (z'.2 : ℝ)) - p.2| ≤ ε := by
  -- Choose `B` large enough that `B^2 ≥ 2 * (K + 1 + M) + 4`, kept opaque for fast `linarith`
  obtain ⟨B, hB_pos, hB_ge2, hB_sq⟩ :
      ∃ B : ℝ, 0 < B ∧ 2 ≤ B ∧ 2 * (K + 1 + M) + 4 ≤ (B - 1) ^ 2 := by
    refine ⟨Real.sqrt (2 * (K + 1 + M) + 4) + 2, by positivity,
      by linarith [Real.sqrt_nonneg (2 * (K + 1 + M) + 4)], ?_⟩
    have hge : Real.sqrt (2 * (K + 1 + M) + 4) ≤ Real.sqrt (2 * (K + 1 + M) + 4) + 2 - 1 := by
      linarith
    have hnn : 0 ≤ 2 * (K + 1 + M) + 4 := by positivity
    calc 2 * (K + 1 + M) + 4 = (Real.sqrt (2 * (K + 1 + M) + 4)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ (Real.sqrt (2 * (K + 1 + M) + 4) + 2 - 1) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * (K + 1 + M) + 4)]) hge
  obtain ⟨C_num, hC_pos, hC_ge1, hC_ge2⟩ :
      ∃ C_num : ℝ, 0 < C_num ∧ B + 1 ≤ C_num ∧
        (4 * B * M + 2 * B + 1) + (K + M) * (B + 1) ≤ C_num :=
    ⟨4 * B + 4 * B * M + 2 * B + 2 + (K + M + 2) * (B + 1),
      by positivity, by nlinarith, by nlinarith⟩
  obtain ⟨R₀, hR₀_pos, hR₀_B, hR₀_C, hR₀_4⟩ :
      ∃ R₀ : ℝ, 0 < R₀ ∧ 4 * B ≤ R₀ ∧ 4 * C_num / ε ≤ R₀ ∧ 4 ≤ R₀ :=
    ⟨max (max (4 * B) (4 * C_num / ε)) 4,
      lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_max_right _ _⟩
  use Nat.ceil (R₀ ^ 2) + 1
  intro r a x η_err ⟨u, v⟩ hr hra haA hx0 hxK hη0 hη1 hrx hu hv huM
  dsimp only at hu hv huM
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hsq_ge : R₀ ≤ Real.sqrt a := by
    have h1 : R₀ ^ 2 ≤ (a : ℝ) := by
      have : Nat.ceil (R₀ ^ 2) ≤ a := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    calc R₀ = Real.sqrt (R₀ ^ 2) := (Real.sqrt_sq hR₀_pos.le).symm
      _ ≤ Real.sqrt a := Real.sqrt_le_sqrt h1
  have hsq_pos : 0 < Real.sqrt a := lt_of_lt_of_le hR₀_pos hsq_ge
  have h4B : 4 * B ≤ Real.sqrt a := le_trans hR₀_B hsq_ge
  have h4C : 4 * C_num / ε ≤ Real.sqrt a := le_trans hR₀_C hsq_ge
  have hsq4 : 4 ≤ Real.sqrt a := le_trans hR₀_4 hsq_ge
  have h1_le_sq : 1 ≤ Real.sqrt a := by linarith
  have ha_sq : Real.sqrt a * Real.sqrt a = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
  set r' : ℕ := rQuant r a u
  set y : ℕ := yQuant a r' v
  set X : ℝ := -Real.log (1 - u)
  have hX0 : 0 ≤ X := by
    simp only [X, neg_nonneg]
    exact Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])
  have hr'_b := rQuant_bounds hr hra hu
  have hy_pos : 1 ≤ y := by unfold y yQuant; omega
  have hr2_le : (r : ℝ) ^ 2 / (a : ℝ) ≤ K + 1 := by
    have := (abs_le.mp hrx).2; linarith
  obtain ⟨hr'_le_B, hr'_err⟩ :=
    rQuant_sq_close hK hM hB_pos hB_ge2 hB_sq hr hra h4B hsq4 hr2_le hu huM
  have hv_err : |((a : ℝ) / ((a + y : ℕ) : ℝ)) - v| ≤ (B + 1) / Real.sqrt a := by
    calc |((a : ℝ) / ((a + y : ℕ) : ℝ)) - v|
        ≤ ((r' : ℝ) + 1) / (a : ℝ) := arrival_ratio_close (by omega) hv
      _ ≤ (B * Real.sqrt a + Real.sqrt a) / (a : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) ha_pos.le
      _ = ((B + 1) * Real.sqrt a) / (Real.sqrt a * Real.sqrt a) := by rw [ha_sq]; ring
      _ = (B + 1) / Real.sqrt a := mul_div_mul_right (B + 1) (Real.sqrt a) hsq_pos.ne'
  have hε_bound : C_num / Real.sqrt a ≤ ε / 4 := by
    rw [div_le_iff₀ hsq_pos]
    have := (div_le_iff₀ hε).mp h4C
    linarith
  have htotal_v : |((a : ℝ) / ((a + y : ℕ) : ℝ)) - v| ≤ ε := by
    have : (B + 1) / Real.sqrt a ≤ C_num / Real.sqrt a :=
      div_le_div_of_nonneg_right hC_ge1 hsq_pos.le
    linarith
  have htotal_x : |((r' : ℝ) ^ 2 / ((a + y : ℕ) : ℝ)) - (x + X) * v| ≤ η_err + ε := by
    have hsplit : ((r' : ℝ) ^ 2 / ((a + y : ℕ) : ℝ)) - (x + X) * v =
        (((r' : ℝ) ^ 2 / (a : ℝ)) - (x + X)) * ((a : ℝ) / ((a + y : ℕ) : ℝ)) +
          (x + X) * (((a : ℝ) / ((a + y : ℕ) : ℝ)) - v) := by
      field_simp [ha_pos.ne', show ((a + y : ℕ) : ℝ) ≠ 0 by positivity]
      ring
    rw [hsplit]
    have hratio_le1 : |((a : ℝ) / ((a + y : ℕ) : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      exact_mod_cast (Nat.le_add_right a y)
    have hdiff_x : |((r' : ℝ) ^ 2 / (a : ℝ)) - (x + X)| ≤
        η_err + (4 * B * M + 2 * B + 1) / Real.sqrt a := by
      have : ((r' : ℝ) ^ 2 / (a : ℝ)) - (x + X) =
          (((r' : ℝ) ^ 2 / (a : ℝ)) - ((r : ℝ) ^ 2 / (a : ℝ) + X)) +
            ((r : ℝ) ^ 2 / (a : ℝ) - x) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by linarith)
    calc |(((r' : ℝ) ^ 2 / (a : ℝ)) - (x + X)) * ((a : ℝ) / ((a + y : ℕ) : ℝ)) +
            (x + X) * (((a : ℝ) / ((a + y : ℕ) : ℝ)) - v)|
        ≤ |((r' : ℝ) ^ 2 / (a : ℝ)) - (x + X)| * |((a : ℝ) / ((a + y : ℕ) : ℝ))| +
            |x + X| * |((a : ℝ) / ((a + y : ℕ) : ℝ)) - v| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (η_err + (4 * B * M + 2 * B + 1) / Real.sqrt a) * 1 +
            (K + M) * ((B + 1) / Real.sqrt a) := by
          refine add_le_add (mul_le_mul hdiff_x hratio_le1 (abs_nonneg _) (by positivity)) ?_
          rw [abs_of_nonneg (by linarith)]
          exact mul_le_mul (by linarith) hv_err (abs_nonneg _) (by positivity)
      _ ≤ η_err + C_num / Real.sqrt a := by
          have : (4 * B * M + 2 * B + 1) / Real.sqrt a + (K + M) * ((B + 1) / Real.sqrt a) =
              ((4 * B * M + 2 * B + 1) + (K + M) * (B + 1)) / Real.sqrt a := by ring
          have hdiv := div_le_div_of_nonneg_right hC_ge2 hsq_pos.le
          linarith
      _ ≤ η_err + ε := by linarith
  exact ⟨show 1 ≤ r' by omega, show r' < a + y by omega, show a < a + y by omega,
    htotal_x, htotal_v⟩

/-! #### Multi-step coupled trajectories, tower identities, and contraction -/

private noncomputable def discTrajState :
    (L : ℕ) → ℕ × ℕ → (Fin L → ℝ × ℝ) → (ℕ × ℕ) × (Fin L → ℝ × ℝ)
  | 0, z, _ => (z, Fin.elim0)
  | L + 1, z, uv =>
    let prev := discTrajState L z (Fin.init uv)
    let z' := discStep prev.1 (uv (Fin.last L))
    (z', Fin.snoc prev.2 ((z'.1 : ℝ) ^ 2 / (z'.2 : ℝ), (prev.1.2 : ℝ) / (z'.2 : ℝ)))

private noncomputable def limTrajState :
    (L : ℕ) → ℝ → (Fin L → ℝ × ℝ) → ℝ × (Fin L → ℝ × ℝ)
  | 0, x, _ => (x, Fin.elim0)
  | L + 1, x, uv =>
    let prev := limTrajState L x (Fin.init uv)
    let p := limStep prev.1 (uv (Fin.last L))
    (p.1, Fin.snoc prev.2 p)

private noncomputable def unifPairPow (L : ℕ) : Measure (Fin L → ℝ × ℝ) :=
  Measure.pi fun _ : Fin L => unifPair

private instance (L : ℕ) : IsProbabilityMeasure (unifPairPow L) := by
  unfold unifPairPow; infer_instance

private lemma measurable_discTrajState (L : ℕ) (z : ℕ × ℕ) :
    Measurable (discTrajState L z) := by
  induction L with
  | zero => exact measurable_const
  | succ L ih =>
    have hinit : Measurable (fun uv : Fin (L + 1) → ℝ × ℝ => Fin.init uv) :=
      Measurable.of_eval fun i => measurable_pi_apply i.castSucc
    have hprev : Measurable (fun uv : Fin (L + 1) → ℝ × ℝ => discTrajState L z (Fin.init uv)) :=
      ih.comp hinit
    have hstep : Measurable (fun p : (ℕ × ℕ) × (ℝ × ℝ) => discStep p.1 p.2) :=
      measurable_from_prod_countable_right measurable_discStep
    have hz' : Measurable (fun uv : Fin (L + 1) → ℝ × ℝ =>
        discStep (discTrajState L z (Fin.init uv)).1 (uv (Fin.last L))) :=
      hstep.comp ((measurable_fst.comp hprev).prodMk (measurable_pi_apply (Fin.last L)))
    refine hz'.prodMk (Measurable.of_eval fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
      have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
      have h1 : Measurable (fun uv : Fin (L + 1) → ℝ × ℝ =>
          ((discStep (discTrajState L z (Fin.init uv)).1 (uv (Fin.last L))).1 : ℝ)) :=
        hcast.comp (measurable_fst.comp hz')
      have h2 : Measurable (fun uv : Fin (L + 1) → ℝ × ℝ =>
          ((discStep (discTrajState L z (Fin.init uv)).1 (uv (Fin.last L))).2 : ℝ)) :=
        hcast.comp (measurable_snd.comp hz')
      have h3 : Measurable (fun uv : Fin (L + 1) → ℝ × ℝ =>
          ((discTrajState L z (Fin.init uv)).1.2 : ℝ)) :=
        hcast.comp (measurable_snd.comp (measurable_fst.comp hprev))
      exact ((h1.pow_const 2).div h2).prodMk (h3.div h2)
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp (measurable_snd.comp hprev)

private lemma measurable_limTrajState (L : ℕ) :
    Measurable (fun p : ℝ × (Fin L → ℝ × ℝ) => limTrajState L p.1 p.2) := by
  induction L with
  | zero => exact measurable_fst.prodMk measurable_const
  | succ L ih =>
    have hinit : Measurable (fun p : ℝ × (Fin (L + 1) → ℝ × ℝ) => (p.1, Fin.init p.2)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hprev : Measurable (fun p : ℝ × (Fin (L + 1) → ℝ × ℝ) =>
        limTrajState L p.1 (Fin.init p.2)) := ih.comp hinit
    have hlast : Measurable (fun p : ℝ × (Fin (L + 1) → ℝ × ℝ) =>
        limStep (limTrajState L p.1 (Fin.init p.2)).1 (p.2 (Fin.last L))) :=
      measurable_limStep.comp
        ((measurable_fst.comp hprev).prodMk
          ((measurable_pi_apply (Fin.last L)).comp measurable_snd))
    refine (measurable_fst.comp hlast).prodMk (Measurable.of_eval fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using hlast
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp (measurable_snd.comp hprev)

private lemma unifPairPow_succ_integral {L : ℕ} {f : (Fin (L + 1) → ℝ × ℝ) → ℝ}
    (hf : Integrable f (unifPairPow (L + 1))) :
    ∫ uv, f uv ∂(unifPairPow (L + 1)) =
      ∫ uv0, (∫ v, f (Fin.snoc uv0 v) ∂unifPair) ∂(unifPairPow L) := by
  let e : (Fin (L + 1) → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (Fin L → ℝ × ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℝ × ℝ) (Fin.last L)
  have hmp : MeasurePreserving e (unifPairPow (L + 1)) (unifPair.prod (unifPairPow L)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) => unifPair) (Fin.last L)
  have hsymm : MeasurePreserving e.symm (unifPair.prod (unifPairPow L)) (unifPairPow (L + 1)) :=
    hmp.symm
  have hsnoc : ∀ (v : ℝ × ℝ) (uv0 : Fin L → ℝ × ℝ), e.symm (v, uv0) = Fin.snoc uv0 v := by
    intro v uv0
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [e, MeasurableEquiv.piFinSuccAbove]
    · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc_castSucc]
  rw [← hsymm.integral_comp' (g := f)]
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × (Fin L → ℝ × ℝ) => f (e.symm p))
      (unifPair.prod (unifPairPow L)) :=
    (hsymm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  rw [integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun uv0 => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [hsnoc]

private lemma record_traj_integral (L n : ℕ)
    (H : (ℕ × ℕ) × (Fin L → ℝ × ℝ) → ℝ) (hH_meas : Measurable H)
    (hH_bd : ∃ C : ℝ, ∀ p, ‖H p‖ ≤ C) :
    ∫ ω, H (record (n + L) ω, fun j : Fin L => rescale (fun i => record i ω) n j) ∂treeMeasure =
      ∫ ω, (∫ uv, H (discTrajState L (record n ω) uv) ∂(unifPairPow L)) ∂treeMeasure := by
  rcases hH_bd with ⟨C, hC⟩
  induction L generalizing C with
  | zero =>
    simp only [Nat.add_zero, discTrajState, integral_const, probReal_univ, one_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    exact congrArg H (Prod.ext rfl (Subsingleton.elim (α := Fin 0 → ℝ × ℝ) _ _))
  | succ L ih =>
    -- Peel off step `n + L → n + L + 1` via `record_step_integral`!
    let k := n + L
    let H_lift : ((i : ↥(Finset.Iic k)) → ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun p =>
      H (p.2, Fin.snoc (fun j : Fin L =>
          let later := p.1 ⟨n + j.1 + 1, Finset.mem_Iic.mpr (by omega)⟩
          let prev := p.1 ⟨n + j.1, Finset.mem_Iic.mpr (by omega)⟩
          ((later.1 : ℝ) ^ 2 / (later.2 : ℝ), (prev.2 : ℝ) / (later.2 : ℝ)))
        ((p.2.1 : ℝ) ^ 2 / (p.2.2 : ℝ),
          ((p.1 ⟨k, Finset.mem_Iic.mpr le_rfl⟩).2 : ℝ) / (p.2.2 : ℝ)))
    have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
    have hH_lift_meas : Measurable H_lift := by
      refine hH_meas.comp (measurable_snd.prodMk (Measurable.of_eval fun j => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
        exact (((hcast.comp (measurable_fst.comp measurable_snd)).pow_const 2).div
            (hcast.comp (measurable_snd.comp measurable_snd))).prodMk
          ((hcast.comp (measurable_snd.comp
            ((measurable_pi_apply _).comp measurable_fst))).div
            (hcast.comp (measurable_snd.comp measurable_snd)))
      · simp only [Fin.snoc_castSucc]
        have hlat : Measurable (fun p : ((i : ↥(Finset.Iic k)) → ℕ × ℕ) × (ℕ × ℕ) =>
            p.1 ⟨n + i.1 + 1, Finset.mem_Iic.mpr (by omega)⟩) :=
          (measurable_pi_apply _).comp measurable_fst
        have hpr : Measurable (fun p : ((i : ↥(Finset.Iic k)) → ℕ × ℕ) × (ℕ × ℕ) =>
            p.1 ⟨n + i.1, Finset.mem_Iic.mpr (by omega)⟩) :=
          (measurable_pi_apply _).comp measurable_fst
        exact (((hcast.comp (measurable_fst.comp hlat)).pow_const 2).div
            (hcast.comp (measurable_snd.comp hlat))).prodMk
          ((hcast.comp (measurable_snd.comp hpr)).div
            (hcast.comp (measurable_snd.comp hlat)))
    have hEq_lhs : ∀ ω : Clocks,
        H (record (n + (L + 1)) ω, fun j : Fin (L + 1) => rescale (fun i => record i ω) n j) =
          H_lift (Preorder.frestrictLe k (fun i => record i ω), record (k + 1) ω) := by
      intro ω
      simp only [H_lift]
      refine congrArg H (Prod.ext (by simp [k, add_assoc]) ?_)
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last, rescale, Preorder.frestrictLe, Fin.val_last, k]; rfl
      · simp only [Fin.snoc_castSucc, rescale, Preorder.frestrictLe, Fin.val_castSucc]; rfl
    have hInt_lhs : Integrable (fun ω =>
        H_lift (Preorder.frestrictLe k (fun i => record i ω), record (k + 1) ω)) treeMeasure := by
      refine Integrable.of_bound
        ((hH_lift_meas.comp (((Preorder.measurable_frestrictLe k).comp
          (Measurable.of_eval measurable_record)).prodMk
          (measurable_record (k + 1)))).aestronglyMeasurable) C
        (Filter.Eventually.of_forall fun ω => hC _)
    simp_rw [hEq_lhs]
    rw [record_step_integral k H_lift hH_lift_meas hInt_lhs]
    -- Replace `recordKernel (record k ω)` with `unifPair.map (discStep (record k ω))` a.e.
    let H_prev : (ℕ × ℕ) × (Fin L → ℝ × ℝ) → ℝ := fun q =>
      ∫ v, H (discStep q.1 v, Fin.snoc q.2
        (((discStep q.1 v).1 : ℝ) ^ 2 / ((discStep q.1 v).2 : ℝ),
          (q.1.2 : ℝ) / ((discStep q.1 v).2 : ℝ))) ∂unifPair
    have hH_prev_meas : Measurable H_prev := by
      have harg_meas : Measurable (fun p : ((ℕ × ℕ) × (Fin L → ℝ × ℝ)) × (ℝ × ℝ) =>
          H (discStep p.1.1 p.2, Fin.snoc p.1.2
            (((discStep p.1.1 p.2).1 : ℝ) ^ 2 / ((discStep p.1.1 p.2).2 : ℝ),
              (p.1.1.2 : ℝ) / ((discStep p.1.1 p.2).2 : ℝ)))) := by
        have hstep_base : Measurable (fun q : (ℕ × ℕ) × (ℝ × ℝ) => discStep q.1 q.2) :=
          measurable_from_prod_countable_right measurable_discStep
        have hstep : Measurable (fun p : ((ℕ × ℕ) × (Fin L → ℝ × ℝ)) × (ℝ × ℝ) =>
            discStep p.1.1 p.2) :=
          hstep_base.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        refine hH_meas.comp (hstep.prodMk (Measurable.of_eval fun j => ?_))
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last]
          exact (((hcast.comp (measurable_fst.comp hstep)).pow_const 2).div
              (hcast.comp (measurable_snd.comp hstep))).prodMk
            ((hcast.comp (measurable_snd.comp
              (measurable_fst.comp measurable_fst))).div
              (hcast.comp (measurable_snd.comp hstep)))
        · simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
      exact harg_meas.stronglyMeasurable.integral_prod_right.measurable
    have hH_prev_bd : ∀ q, ‖H_prev q‖ ≤ max C 0 := fun q => by
      calc ‖H_prev q‖ ≤ ∫ v, ‖H (discStep q.1 v, Fin.snoc q.2
              (((discStep q.1 v).1 : ℝ) ^ 2 / ((discStep q.1 v).2 : ℝ),
                (q.1.2 : ℝ) / ((discStep q.1 v).2 : ℝ)))‖ ∂unifPair :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _v, max C 0 ∂unifPair := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun v =>
                le_trans (hC _) (le_max_left C 0))
        _ = max C 0 := by simp
    have hcongr_step : ∀ᵐ ω ∂treeMeasure,
        (∫ z', H_lift (Preorder.frestrictLe k (fun i => record i ω), z')
          ∂(recordKernel (record k ω))) =
        H_prev (record (n + L) ω, fun j : Fin L => rescale (fun i => record i ω) n j) := by
      filter_upwards [record_ae_valid] with ω hω
      have hk1 : 1 ≤ (record k ω).1 := (hω.1 k).1
      have hk2 : (record k ω).1 < (record k ω).2 := (hω.1 k).2.1
      rw [show record k ω = ((record k ω).1, (record k ω).2) from rfl,
        ← unifPair_map_discStep hk1 hk2,
        integral_map (measurable_discStep _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      rfl
    rw [integral_congr_ae hcongr_step, ih H_prev hH_prev_meas (max C 0) hH_prev_bd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    have hint_uv : Integrable (fun uv => H (discTrajState (L + 1) (record n ω) uv))
        (unifPairPow (L + 1)) :=
      Integrable.of_bound
        ((hH_meas.comp (measurable_discTrajState (L + 1) (record n ω))).aestronglyMeasurable) C
        (Filter.Eventually.of_forall fun uv => hC _)
    rw [unifPairPow_succ_integral hint_uv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun uv0 => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [discTrajState, Fin.init_snoc, Fin.snoc_last]

private noncomputable def limRecStep :
    (k : ℕ) → ℝ → (Fin k → ℝ × ℝ) → ℝ × (Fin k → ℝ × ℝ)
  | 0, x, _ => (x, Fin.elim0)
  | k + 1, x, w =>
    let prev := limRecStep k x (Fin.init w)
    let p := ((prev.1 + (w (Fin.last k)).1) * (w (Fin.last k)).2, (w (Fin.last k)).2)
    (p.1, Fin.snoc prev.2 p)

private lemma limitPair_traj_integral (L : ℕ)
    (H : ℝ × (Fin L → ℝ × ℝ) → ℝ) (hH_meas : Measurable H)
    (hH_bd : ∃ C : ℝ, ∀ p, ‖H p‖ ≤ C) :
    ∫ u, H (xi u L, fun j : Fin L => limitPair j u) ∂limitMeasure =
      ∫ x, (∫ uv, H (limTrajState L x uv) ∂(unifPairPow L)) ∂(expMeasure 1) := by
  have hrec_meas : ∀ k : ℕ, Measurable (fun p : ℝ × (Fin k → ℝ × ℝ) => limRecStep k p.1 p.2) := by
    intro k
    induction k with
    | zero => exact measurable_fst.prodMk measurable_const
    | succ k ih =>
      have hinit : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) => (p.1, Fin.init p.2)) :=
        measurable_fst.prodMk (Measurable.of_eval fun i =>
          (measurable_pi_apply i.castSucc).comp measurable_snd)
      have hprev := ih.comp hinit
      have hw1 : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) => (p.2 (Fin.last k)).1) :=
        measurable_fst.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
      have hw2 : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) => (p.2 (Fin.last k)).2) :=
        measurable_snd.comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd)
      have hlast : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) =>
          (((limRecStep k p.1 (Fin.init p.2)).1 + (p.2 (Fin.last k)).1) * (p.2 (Fin.last k)).2,
            (p.2 (Fin.last k)).2)) :=
        (((measurable_fst.comp hprev).add hw1).mul hw2).prodMk hw2
      refine (measurable_fst.comp hlast).prodMk (Measurable.of_eval fun j => ?_)
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.snoc_last] using hlast
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply i).comp (measurable_snd.comp hprev)
  have hrec_eq_lim : ∀ (k : ℕ) (x : ℝ) (uv : Fin k → ℝ × ℝ),
      limTrajState k x uv = limRecStep k x (fun j => (-Real.log (1 - (uv j).1), (uv j).2)) := by
    intro k x uv
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [limTrajState, limRecStep, limStep]
      have hinit_eq : (fun j : Fin k => (-Real.log (1 - (Fin.init uv j).1), (Fin.init uv j).2)) =
          Fin.init (fun j : Fin (k + 1) => (-Real.log (1 - (uv j).1), (uv j).2)) := rfl
      rw [ih (Fin.init uv), hinit_eq]
  have hrec_eq_u : ∀ (k : ℕ) (u : (ℕ ⊕ ℕ) → ℝ),
      (xi u k, fun j : Fin k => limitPair j u) =
        limRecStep k (u (Sum.inl 0))
          (fun j : Fin k => (u (Sum.inl (j.1 + 1)), u (Sum.inr j.1))) := by
    intro k u
    induction k with
    | zero =>
      refine Prod.ext rfl (Subsingleton.elim _ _)
    | succ k ih =>
      simp only [limRecStep]
      have hinit_eq : Fin.init (fun j : Fin (k + 1) => (u (Sum.inl (j.1 + 1)), u (Sum.inr j.1))) =
          fun j : Fin k => (u (Sum.inl (j.1 + 1)), u (Sum.inr j.1)) := rfl
      rw [hinit_eq, ← ih]
      refine Prod.ext rfl ?_
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [Fin.snoc_last, limitPair]; rfl
      · simp [Fin.snoc_castSucc]
  -- Now show `(u (Sum.inl 0), fun j : Fin L => (u (Sum.inl (j.1 + 1)), u (Sum.inr j.1)))` under
  -- `limitMeasure` has the exact same law as
  -- `(x, fun j => (-log (1 - (uv j).1), (uv j).2))` under `(expMeasure 1).prod (unifPairPow L)`!
  let Φ : ((ℕ ⊕ ℕ) → ℝ) → ℝ × (Fin L → ℝ × ℝ) := fun u =>
    (u (Sum.inl 0), fun j : Fin L => (u (Sum.inl (j.1 + 1)), u (Sum.inr j.1)))
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_apply (Sum.inl 0)).prodMk (Measurable.of_eval fun j =>
      (measurable_pi_apply (Sum.inl (j.1 + 1))).prodMk (measurable_pi_apply (Sum.inr j.1)))
  have hΦ_law :
      limitMeasure.map Φ = (expMeasure 1).prod (Measure.pi fun _ : Fin L => innovLaw) := by
    let ι : Option (Fin L × Bool) ↪ ℕ ⊕ ℕ :=
      { toFun := fun
          | none => Sum.inl 0
          | some (j, false) => Sum.inl (j.1 + 1)
          | some (j, true) => Sum.inr j.1
        inj' := by
          intro a b h
          cases a with
          | none =>
            cases b with
            | none => rfl
            | some p => rcases p with ⟨j, b⟩; cases b <;> simp at h
          | some p =>
            rcases p with ⟨j₁, b₁⟩
            cases b with
            | none => cases b₁ <;> simp at h
            | some q =>
              rcases q with ⟨j₂, b₂⟩
              cases b₁ <;> cases b₂ <;>
                simp only [Sum.inl.injEq, Sum.inr.injEq, Nat.add_right_cancel_iff, reduceCtorEq]
                  at h
              · exact congrArg some (Prod.ext (Fin.ext h) rfl)
              · exact congrArg some (Prod.ext (Fin.ext h) rfl) }
    let e_fin : (Option (Fin L × Bool) → ℝ) ≃ᵐ ℝ × (Fin L → ℝ × ℝ) :=
      { toFun := fun f => (f none, fun j => (f (some (j, false)), f (some (j, true))))
        invFun := fun p => fun
          | none => p.1
          | some (j, false) => (p.2 j).1
          | some (j, true) => (p.2 j).2
        left_inv := fun f => by
          funext x; cases x with
          | none => rfl
          | some q => rcases q with ⟨j, b⟩; cases b <;> rfl
        right_inv := fun p => by
          rcases p with ⟨x, g⟩; simp
        measurable_toFun :=
          (measurable_pi_apply none).prodMk (Measurable.of_eval fun j =>
            (measurable_pi_apply (some (j, false))).prodMk (measurable_pi_apply (some (j, true))))
        measurable_invFun := Measurable.of_eval fun x => by
          cases x with
          | none => exact measurable_fst
          | some q =>
            rcases q with ⟨j, b⟩
            cases b
            · exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
            · exact measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd) }
    have hcomp : Φ = e_fin ∘ (fun (u : (ℕ ⊕ ℕ) → ℝ) (k : Option (Fin L × Bool)) => u (ι k)) := rfl
    have hpi_fin : limitMeasure.map (fun (u : (ℕ ⊕ ℕ) → ℝ) (k : Option (Fin L × Bool)) => u (ι k)) =
        Measure.pi fun k : Option (Fin L × Bool) => inputLaw (ι k) := by
      have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := inputLaw) ι.injective
      rw [Measure.infinitePi_eq_pi (μ := fun k : Option (Fin L × Bool) => inputLaw (ι k))] at h1
      exact h1
    rw [hcomp, ← Measure.map_map e_fin.measurable
      (Measurable.of_eval fun k => measurable_pi_apply (ι k)), hpi_fin]
    have hsymm_eq : ((expMeasure 1).prod (Measure.pi fun _ : Fin L => innovLaw)).map e_fin.symm =
        Measure.pi fun k : Option (Fin L × Bool) => inputLaw (ι k) := by
      symm
      refine Measure.pi_eq fun A hA => ?_
      rw [Measure.map_apply e_fin.symm.measurable (MeasurableSet.univ_pi hA)]
      have hpre : e_fin.symm ⁻¹' Set.univ.pi A =
          A none ×ˢ Set.univ.pi fun j : Fin L => A (some (j, false)) ×ˢ A (some (j, true)) := by
        ext ⟨x, g⟩
        simp only [mem_preimage, mem_univ_pi, mem_prod, e_fin]
        constructor
        · intro h
          exact ⟨h none, fun j => ⟨h (some (j, false)), h (some (j, true))⟩⟩
        · rintro ⟨h0, h1⟩ k
          cases k with
          | none => exact h0
          | some q =>
            rcases q with ⟨j, b⟩
            cases b with
            | false => exact (h1 j).1
            | true => exact (h1 j).2
      rw [hpre, Measure.prod_prod, Measure.pi_pi]
      simp_rw [innovLaw, Measure.prod_prod]
      rw [Fintype.prod_option, Fintype.prod_prod_type]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.prod_bool, mul_comm]
      rfl
    have hback := congrArg (Measure.map e_fin) hsymm_eq
    simp only [Measure.map_map e_fin.measurable e_fin.symm.measurable,
      MeasurableEquiv.self_comp_symm, Measure.map_id] at hback
    exact hback.symm
  -- Show `((expMeasure 1).prod (unifPairPow L)).map Ψ = (expMeasure 1).prod (pi innovLaw)`
  have hm_log : Measurable (fun u : ℝ => -Real.log (1 - u)) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg
  have hm_uv : Measurable (fun uv : ℝ × ℝ => (-Real.log (1 - uv.1), uv.2)) :=
    (hm_log.comp measurable_fst).prodMk measurable_snd
  have hm_pi : Measurable (fun uv : Fin L → ℝ × ℝ =>
      fun j : Fin L => (-Real.log (1 - (uv j).1), (uv j).2)) :=
    Measurable.of_eval fun j => hm_uv.comp (measurable_pi_apply j)
  let Ψ : ℝ × (Fin L → ℝ × ℝ) → ℝ × (Fin L → ℝ × ℝ) :=
    Prod.map id (fun uv j => (-Real.log (1 - (uv j).1), (uv j).2))
  have hΨ_meas : Measurable Ψ := measurable_id.prodMap hm_pi
  have hΨ_law : ((expMeasure 1).prod (unifPairPow L)).map Ψ =
      (expMeasure 1).prod (Measure.pi fun _ : Fin L => innovLaw) := by
    have hmap_pi : (unifPairPow L).map
        (fun uv : Fin L → ℝ × ℝ => fun j : Fin L => (-Real.log (1 - (uv j).1), (uv j).2)) =
        Measure.pi fun _ : Fin L => innovLaw := by
      symm
      refine Measure.pi_eq fun A hA => ?_
      rw [Measure.map_apply hm_pi (MeasurableSet.univ_pi hA)]
      have hpre : (fun uv : Fin L → ℝ × ℝ =>
            fun j : Fin L => (-Real.log (1 - (uv j).1), (uv j).2)) ⁻¹' Set.univ.pi A =
          Set.univ.pi fun j : Fin L =>
            (fun uv : ℝ × ℝ => (-Real.log (1 - uv.1), uv.2)) ⁻¹' A j := by
        ext uv; simp
      rw [hpre, unifPairPow, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : unifPair.map (fun uv : ℝ × ℝ => (-Real.log (1 - uv.1), uv.2)) = innovLaw := by
        unfold unifPair innovLaw
        have hf : (fun uv : ℝ × ℝ => (-Real.log (1 - uv.1), uv.2)) =
            Prod.map (fun u : ℝ => -Real.log (1 - u)) id := rfl
        rw [hf, ← Measure.map_prod_map _ _ hm_log measurable_id,
          unif01_map_neg_log_one_sub, Measure.map_id]
      rw [← h1, Measure.map_apply hm_uv (hA j)]
    dsimp only [Ψ]
    rw [← Measure.map_prod_map _ _ measurable_id hm_pi, Measure.map_id, hmap_pi]
  rcases hH_bd with ⟨C, hC⟩
  have hcomp_meas : Measurable (fun p : ℝ × (Fin L → ℝ × ℝ) => H (limRecStep L p.1 p.2)) :=
    hH_meas.comp (hrec_meas L)
  have hInt_prod : Integrable (fun p : ℝ × (Fin L → ℝ × ℝ) => H (limTrajState L p.1 p.2))
      ((expMeasure 1).prod (unifPairPow L)) :=
    Integrable.of_bound ((hH_meas.comp (measurable_limTrajState L)).aestronglyMeasurable) C
      (Filter.Eventually.of_forall fun p => hC _)
  calc ∫ u, H (xi u L, fun j : Fin L => limitPair j u) ∂limitMeasure
      = ∫ u, (fun p => H (limRecStep L p.1 p.2)) (Φ u) ∂limitMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only; rw [hrec_eq_u L u]
    _ = ∫ p, H (limRecStep L p.1 p.2) ∂(limitMeasure.map Φ) :=
        (integral_map hΦ_meas.aemeasurable hcomp_meas.aestronglyMeasurable).symm
    _ = ∫ p, H (limRecStep L p.1 p.2) ∂(((expMeasure 1).prod (unifPairPow L)).map Ψ) := by
        rw [hΦ_law, hΨ_law]
    _ = ∫ p, H (limRecStep L (Ψ p).1 (Ψ p).2) ∂((expMeasure 1).prod (unifPairPow L)) :=
        integral_map hΨ_meas.aemeasurable hcomp_meas.aestronglyMeasurable
    _ = ∫ p, H (limTrajState L p.1 p.2) ∂((expMeasure 1).prod (unifPairPow L)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨x, uv⟩ => ?_)
        dsimp only [Ψ, Prod.map, id]; rw [hrec_eq_lim L x uv]
    _ = ∫ x, (∫ uv, H (limTrajState L x uv) ∂(unifPairPow L)) ∂(expMeasure 1) :=
        integral_prod _ hInt_prod

private lemma limTrajState_sub (L : ℕ) (x y : ℝ) (uv : Fin L → ℝ × ℝ) :
    (limTrajState L x uv).1 - (limTrajState L y uv).1 =
      (x - y) * ∏ i : Fin L, (uv i).2 ∧
    ∀ j : Fin L,
      ((limTrajState L x uv).2 j).1 - ((limTrajState L y uv).2 j).1 =
        (x - y) * ∏ i : Fin (j.1 + 1), (uv ⟨i.1, by omega⟩).2 ∧
      ((limTrajState L x uv).2 j).2 = ((limTrajState L y uv).2 j).2 := by
  induction L with
  | zero =>
    refine ⟨by simp [limTrajState], fun j => Fin.elim0 j⟩
  | succ L ih =>
    rcases ih (Fin.init uv) with ⟨hlast_ih, hcoord_ih⟩
    have hstep_sub : (limTrajState (L + 1) x uv).1 - (limTrajState (L + 1) y uv).1 =
        (x - y) * ∏ i : Fin (L + 1), (uv i).2 := by
      simp only [limTrajState, limStep]
      rw [Fin.prod_univ_castSucc]
      have : ((limTrajState L x (Fin.init uv)).1 + -Real.log (1 - (uv (Fin.last L)).1)) *
            (uv (Fin.last L)).2 -
          ((limTrajState L y (Fin.init uv)).1 + -Real.log (1 - (uv (Fin.last L)).1)) *
            (uv (Fin.last L)).2 =
          ((limTrajState L x (Fin.init uv)).1 - (limTrajState L y (Fin.init uv)).1) *
            (uv (Fin.last L)).2 := by ring
      rw [this, hlast_ih]
      simp only [Fin.init, mul_assoc]
    refine ⟨hstep_sub, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [limTrajState, Fin.snoc_last]
      refine ⟨?_, rfl⟩
      rw [show (limStep (limTrajState L x (Fin.init uv)).1 (uv (Fin.last L))).1 -
          (limStep (limTrajState L y (Fin.init uv)).1 (uv (Fin.last L))).1 =
          (x - y) * ∏ i : Fin (L + 1), (uv i).2 from hstep_sub]
      rfl
    · simp only [limTrajState, Fin.snoc_castSucc]
      refine ⟨?_, (hcoord_ih i).2⟩
      rw [(hcoord_ih i).1]
      rfl

private lemma finset_prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma unif01_integral_id : ∫ v : ℝ, v ∂unif01 = 1 / 2 := by
  unfold unif01
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp [integral_id]

private lemma unifPair_integral_snd : ∫ p : ℝ × ℝ, p.2 ∂unifPair = 1 / 2 := by
  have hint : Integrable (fun p : ℝ × ℝ => p.2) unifPair := by
    refine Integrable.of_bound measurable_snd.aestronglyMeasurable 1 ?_
    filter_upwards [ae_iff.mpr unifPair_compl_Ioo_eq_zero] with ⟨u, v⟩ ⟨_, hv⟩
    dsimp only at hv ⊢
    rw [Real.norm_of_nonneg hv.1.le]; exact hv.2.le
  unfold unifPair at hint ⊢
  rw [integral_prod _ hint]
  simp [unif01_integral_id]

private lemma unifPairPow_integral_prod_snd (L k : ℕ) (hk : k ≤ L) :
    ∫ uv : Fin L → ℝ × ℝ, (∏ i : Fin k, (uv ⟨i.1, by omega⟩).2) ∂(unifPairPow L) =
      (1 / 2 : ℝ) ^ k := by
  induction L generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ L ih =>
    have hint : Integrable (fun uv : Fin (L + 1) → ℝ × ℝ =>
        ∏ i : Fin k, (uv ⟨i.1, by omega⟩).2) (unifPairPow (L + 1)) := by
      refine Integrable.of_bound
        ((Finset.measurable_prod _ fun i _ =>
          measurable_snd.comp (measurable_pi_apply _)).aestronglyMeasurable) 1 ?_
      have hall : ∀ j : Fin (L + 1), ∀ᵐ uv ∂(unifPairPow (L + 1)), (uv j).2 ∈ Ioo (0 : ℝ) 1 := by
        intro j
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (L + 1) => unifPair) j
        rw [ae_iff]
        have hsub : {uv : Fin (L + 1) → ℝ × ℝ | ¬ (uv j).2 ∈ Ioo (0 : ℝ) 1} ⊆
            (fun uv : Fin (L + 1) → ℝ × ℝ => uv j) ⁻¹' ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ) := by
          intro uv huv hmem; exact huv hmem.2
        refine measure_mono_null hsub ?_
        unfold unifPairPow
        rw [hmp.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).compl.nullMeasurableSet]
        exact unifPair_compl_Ioo_eq_zero
      filter_upwards [ae_all_iff.mpr hall] with uv huv
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (huv _).1.le)]
      exact finset_prod_le_one_real _ _ (fun i _ => (huv _).1.le) (fun i _ => (huv _).2.le)
    rw [unifPairPow_succ_integral hint]
    by_cases hkl : k ≤ L
    · have hinner : ∀ uv0 : Fin L → ℝ × ℝ,
          ∫ v, (∏ i : Fin k, ((Fin.snoc uv0 v : Fin (L + 1) → ℝ × ℝ) ⟨i.1, by omega⟩).2) ∂unifPair =
            ∏ i : Fin k, (uv0 ⟨i.1, by omega⟩).2 := fun uv0 => by
        have hcongr : ∀ v : ℝ × ℝ,
            (∏ i : Fin k, ((Fin.snoc uv0 v : Fin (L + 1) → ℝ × ℝ) ⟨i.1, by omega⟩).2) =
              ∏ i : Fin k, (uv0 ⟨i.1, by omega⟩).2 := fun v =>
          Finset.prod_congr rfl fun i _ => by
            have : (⟨i.1, by omega⟩ : Fin (L + 1)) = (⟨i.1, by omega⟩ : Fin L).castSucc := rfl
            rw [this, Fin.snoc_castSucc]
        simp_rw [hcongr]
        simp
      simp_rw [hinner]
      exact ih k hkl
    · have hk_eq : k = L + 1 := by omega
      subst hk_eq
      have hinner : ∀ uv0 : Fin L → ℝ × ℝ,
          ∫ v, (∏ i : Fin (L + 1),
              ((Fin.snoc uv0 v : Fin (L + 1) → ℝ × ℝ) ⟨i.1, by omega⟩).2) ∂unifPair =
            (∏ i : Fin L, (uv0 ⟨i.1, by omega⟩).2) * (1 / 2 : ℝ) := fun uv0 => by
        have hcongr : ∀ v : ℝ × ℝ,
            (∏ i : Fin (L + 1),
                ((Fin.snoc uv0 v : Fin (L + 1) → ℝ × ℝ) ⟨i.1, by omega⟩).2) =
              (∏ i : Fin L, (uv0 ⟨i.1, by omega⟩).2) * v.2 := fun v => by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have : (⟨i.castSucc.1, by omega⟩ : Fin (L + 1)) = i.castSucc := rfl
            rw [this, Fin.snoc_castSucc]
          · have : (⟨(Fin.last L).1, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext rfl
            rw [this, Fin.snoc_last]
        simp_rw [hcongr, integral_const_mul, unifPair_integral_snd]
      simp_rw [hinner, integral_mul_const, ih L le_rfl, pow_succ]

private lemma discTrajState_close_limTrajState (L : ℕ) {K M ε : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hε : 0 < ε) :
    ∃ A₀ : ℕ, ∀ {r a : ℕ} {uv : Fin L → ℝ × ℝ},
      1 ≤ r → r < a → A₀ ≤ a → (r : ℝ) ^ 2 / (a : ℝ) ≤ K →
      (∀ j : Fin L, (uv j).1 ∈ Ioo (0 : ℝ) 1 ∧ (uv j).2 ∈ Ioo (0 : ℝ) 1 ∧
        -Real.log (1 - (uv j).1) ≤ M) →
      let dS := discTrajState L (r, a) uv
      let lS := limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv
      1 ≤ dS.1.1 ∧ dS.1.1 < dS.1.2 ∧ a ≤ dS.1.2 ∧
      0 ≤ lS.1 ∧ lS.1 ≤ K + (L : ℝ) * M ∧
      |((dS.1.1 : ℝ) ^ 2 / (dS.1.2 : ℝ)) - lS.1| ≤ ε ∧
      ∀ j : Fin L,
        dist (dS.2 j) (lS.2 j) ≤ ε ∧
        0 ≤ (lS.2 j).1 ∧ (lS.2 j).1 ≤ K + (L : ℝ) * M ∧
        0 ≤ (lS.2 j).2 ∧ (lS.2 j).2 ≤ 1 := by
  induction L generalizing ε with
  | zero =>
    use 1
    intro r a uv hr hra ha hK' _
    refine ⟨hr, hra, le_rfl, by dsimp [limTrajState]; positivity,
      by simpa [limTrajState] using hK', by simp [discTrajState, limTrajState, hε.le],
      fun j => Fin.elim0 j⟩
  | succ L ih =>
    let ε' := min (ε / 2) (1 / 2)
    have hε' : 0 < ε' := lt_min (half_pos hε) (by norm_num)
    obtain ⟨A₁, hA₁⟩ := ih hε'
    obtain ⟨A₂, hA₂⟩ := discStep_close_limStep (K := K + (L : ℝ) * M) (M := M) (ε := ε')
      (by positivity) hM hε'
    use max A₁ A₂
    intro r a uv hr hra ha hK' huv
    have hinit_uv : ∀ j : Fin L, (Fin.init uv j).1 ∈ Ioo (0 : ℝ) 1 ∧
        (Fin.init uv j).2 ∈ Ioo (0 : ℝ) 1 ∧ -Real.log (1 - (Fin.init uv j).1) ≤ M :=
      fun j => huv j.castSucc
    obtain ⟨hd1, hd2, hda, hl0, hlK, herr_prev, hcoord_prev⟩ :=
      hA₁ hr hra (le_trans (le_max_left _ _) ha) hK' hinit_uv
    have hlast_uv := huv (Fin.last L)
    have hstep := hA₂ hd1 hd2 (le_trans (le_trans (le_max_right _ _) ha) hda)
      hl0 hlK hε'.le (le_trans (min_le_right _ _) (by norm_num)) herr_prev
      hlast_uv.1 hlast_uv.2.1 hlast_uv.2.2
    rcases hstep with ⟨hs1, hs2, hs3, hsx, hsv⟩
    have hX_nn : 0 ≤ -Real.log (1 - (uv (Fin.last L)).1) := by
      rw [neg_nonneg]
      exact Real.log_nonpos (by linarith [hlast_uv.1.2]) (by linarith [hlast_uv.1.1])
    have hl_next_nn : 0 ≤ (limStep (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) (Fin.init uv)).1
        (uv (Fin.last L))).1 := by
      simp only [limStep]; exact mul_nonneg (by linarith) hlast_uv.2.1.1.le
    have hl_next_le : (limStep (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) (Fin.init uv)).1
        (uv (Fin.last L))).1 ≤ K + ((L + 1 : ℕ) : ℝ) * M := by
      simp only [limStep]
      calc ((limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) (Fin.init uv)).1 +
              -Real.log (1 - (uv (Fin.last L)).1)) * (uv (Fin.last L)).2
          ≤ ((limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) (Fin.init uv)).1 +
              -Real.log (1 - (uv (Fin.last L)).1)) * 1 :=
            mul_le_mul_of_nonneg_left hlast_uv.2.1.2.le (by linarith)
        _ ≤ (K + (L : ℝ) * M) + M := by linarith [hlast_uv.2.2]
        _ = K + ((L + 1 : ℕ) : ℝ) * M := by push_cast; ring
    have h2ε' : ε' + ε' ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
    refine ⟨hs1, hs2, le_trans hda hs3.le, hl_next_nn, hl_next_le, le_trans hsx h2ε', fun j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [discTrajState, limTrajState, Fin.snoc_last]
      refine ⟨?_, hl_next_nn, hl_next_le, hlast_uv.2.1.1.le, hlast_uv.2.1.2.le⟩
      rw [Prod.dist_eq]
      exact max_le (by rw [Real.dist_eq]; exact le_trans hsx h2ε')
        (by rw [Real.dist_eq]; exact le_trans hsv (by linarith [min_le_left (ε / 2) (1 / 2)]))
    · simp only [discTrajState, limTrajState, Fin.snoc_castSucc]
      obtain ⟨hd_i, hl0_i, hlK_i, hv0_i, hv1_i⟩ := hcoord_prev i
      exact ⟨le_trans hd_i (by linarith [min_le_left (ε / 2) (1 / 2)]), hl0_i,
        le_trans hlK_i (by push_cast; nlinarith), hv0_i, hv1_i⟩

/-! #### Convergence in distribution on `Fin m` and arbitrary `J : Finset ℕ` -/

private lemma expMeasure_one_Iio_zero : expMeasure (1 : ℝ) (Iio 0) = 0 := by
  rw [← lintegral_indicator_one measurableSet_Iio,
    lintegral_expMeasure_one (measurable_one.indicator measurableSet_Iio)]
  refine setLIntegral_eq_zero measurableSet_Ioi fun t ht => ?_
  simp [show ¬ t < (0 : ℝ) by linarith [show (0 : ℝ) < t from ht]]

private lemma expMeasure_one_id_integrable_and_le :
    Integrable (fun y : ℝ => y) (expMeasure (1 : ℝ)) ∧
    ∫ y : ℝ, y ∂(expMeasure (1 : ℝ)) ≤ 1 := by
  have hae_nn : ∀ᵐ y ∂(expMeasure (1 : ℝ)), 0 ≤ y := by
    rw [ae_iff]
    have : {y : ℝ | ¬ 0 ≤ y} = Iio 0 := by ext y; simp [not_le]
    rw [this]; exact expMeasure_one_Iio_zero
  have hl_le : ∫⁻ y, ENNReal.ofReal y ∂(expMeasure (1 : ℝ)) ≤ 1 := by
    rw [lintegral_expMeasure_one ENNReal.measurable_ofReal]
    have hEq_in : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal t =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
    rw [hEq_in]
    let E : ℕ → Set ℝ := fun N => Ioc 0 (N : ℝ)
    have hmono : Monotone E := fun N₁ N₂ hN t ht =>
      ⟨ht.1, le_trans ht.2 (Nat.cast_le.mpr hN)⟩
    have hunion : ⋃ N : ℕ, E N = Ioi (0 : ℝ) := by
      ext t; simp only [mem_iUnion, E, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => let ⟨N, hN⟩ := exists_nat_ge t; ⟨N, h1, hN⟩⟩
    have hm_f : Measurable (fun t : ℝ => ENNReal.ofReal (t * Real.exp (-t))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_id.mul (Real.measurable_exp.comp measurable_id.neg))
    rw [← hunion, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
    have hind : (⋃ N : ℕ, E N).indicator (fun t : ℝ => ENNReal.ofReal (t * Real.exp (-t))) =
        fun t => ⨆ N : ℕ, (E N).indicator (fun t : ℝ => ENNReal.ofReal (t * Real.exp (-t))) t := by
      funext t
      by_cases ht : t ∈ ⋃ N : ℕ, E N
      · simp only [Set.indicator_of_mem ht]
        rcases mem_iUnion.mp ht with ⟨N₀, hN₀⟩
        exact le_antisymm (le_iSup_of_le N₀ (by simp [hN₀]))
          (iSup_le fun N => by by_cases hN : t ∈ E N <;> simp [hN])
      · simp only [Set.indicator_of_notMem ht]
        symm
        exact ENNReal.iSup_eq_zero.mpr fun N => by
          have : t ∉ E N := fun h => ht (mem_iUnion.mpr ⟨N, h⟩)
          simp [this]
    rw [hind, lintegral_iSup (fun N => hm_f.indicator measurableSet_Ioc)
      (fun N₁ N₂ hN t => Set.indicator_le_indicator_of_subset (hmono hN) (fun _ => bot_le) t)]
    refine iSup_le fun N => ?_
    rw [lintegral_indicator measurableSet_Ioc]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt (fun x : ℝ => -(x + 1) * Real.exp (-x)) (t * Real.exp (-t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) t :=
        ((hasDerivAt_id t).add_const (1 : ℝ)).neg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert h1.mul h2 using 1; ring
    have hcont : ContinuousOn (fun t : ℝ => t * Real.exp (-t)) (uIcc (0 : ℝ) (N : ℝ)) :=
      (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    have hint : IntervalIntegrable (fun t : ℝ => t * Real.exp (-t)) volume 0 (N : ℝ) :=
      hcont.intervalIntegrable
    have hintOn : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioc 0 (N : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).mp hint
    rw [← ofReal_integral_eq_lintegral_ofReal hintOn
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        mul_nonneg ht.1.le (Real.exp_nonneg _)),
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg N),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hval : -(↑N + 1) * Real.exp (-↑N) - -(0 + 1) * Real.exp (-0) =
        1 - ((N : ℝ) + 1) * Real.exp (-(N : ℝ)) := by simp; ring
    rw [hval]
    have hnn : 0 ≤ ((N : ℝ) + 1) * Real.exp (-(N : ℝ)) := by positivity
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hint : Integrable (fun y : ℝ => y) (expMeasure (1 : ℝ)) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hae_nn]
    exact lt_of_le_of_lt hl_le ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae_nn] at hl_le
  exact (ENNReal.ofReal_le_one).mp hl_le

private lemma rescale_fin_integral_tendsto (m : ℕ)
    (F : BoundedContinuousFunction (Fin m → ℝ × ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, F (fun j : Fin m => rescale (fun i => record i ω) n j) ∂treeMeasure)
      atTop (𝓝 (∫ u, F (fun j : Fin m => limitPair j u) ∂limitMeasure)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set I_lim : ℝ := ∫ u, F (fun j : Fin m => limitPair j u) ∂limitMeasure
  set C_F : ℝ := ‖F‖ + 1
  have hC_pos : 0 < C_F := by positivity
  have hF_bd : ∀ w, ‖F w‖ ≤ C_F := fun w => le_trans (F.norm_coe_le_norm w) (by simp [C_F])
  -- Step 1: Choose `K ≥ 1` so `2 * C_F * (19 / K) < ε / 5`
  set K : ℝ := max 1 (2 * C_F * 19 * 5 / ε + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_tail : 2 * C_F * (19 / K) < ε / 5 := by
    have hK_gt : 2 * C_F * 19 * 5 / ε < K := by
      have := le_max_right (1 : ℝ) (2 * C_F * 19 * 5 / ε + 1); linarith
    have h1 : 2 * C_F * 19 * 5 < K * ε := (div_lt_iff₀ hε).mp hK_gt
    rw [show 2 * C_F * (19 / K) = (2 * C_F * 19) / K by ring, div_lt_div_iff₀ hK_pos (by norm_num)]
    linarith
  -- Step 2: Choose `M₁ ≥ 1` so `2 * C_F * m * exp (-M₁) < ε / 15`
  set M₁ : ℝ := max 1 (Real.log (2 * C_F * ((m : ℝ) + 1) * 15 / ε + 1) + 1)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₁_tail : 2 * C_F * ((m : ℝ) * Real.exp (-M₁)) < ε / 15 := by
    have hlog_lt : Real.log (2 * C_F * ((m : ℝ) + 1) * 15 / ε + 1) < M₁ := by
      have := le_max_right (1 : ℝ) (Real.log (2 * C_F * ((m : ℝ) + 1) * 15 / ε + 1) + 1)
      linarith
    have hexp_gt : 2 * C_F * ((m : ℝ) + 1) * 15 / ε + 1 < Real.exp M₁ := by
      rw [← Real.exp_log (by positivity : 0 < 2 * C_F * ((m : ℝ) + 1) * 15 / ε + 1)]
      exact Real.exp_lt_exp.mpr hlog_lt
    have hinv : Real.exp (-M₁) = (Real.exp M₁)⁻¹ := Real.exp_neg M₁
    rw [hinv]
    have h1 : 2 * C_F * ((m : ℝ) + 1) * 15 < ε * Real.exp M₁ := by
      have := (div_lt_iff₀ hε).mp (lt_trans (by linarith) hexp_gt); linarith
    have h2 : 2 * C_F * (m : ℝ) * 15 < ε * Real.exp M₁ := by
      have : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
      nlinarith
    have h3 : 2 * C_F * ((m : ℝ) * (Real.exp M₁)⁻¹) = (2 * C_F * (m : ℝ)) / Real.exp M₁ := by ring
    rw [h3, div_lt_div_iff₀ (Real.exp_pos M₁) (by norm_num)]
    linarith
  -- Uniform continuity of `F` on `B₁ = Set.univ.pi (fun _ : Fin m => Icc 0 (M₁ + 1) ×ˢ Icc 0 1)`
  let B₁ : Set (Fin m → ℝ × ℝ) := Set.univ.pi fun _ : Fin m => Icc 0 (M₁ + 1) ×ˢ Icc 0 1
  have hB₁_comp : IsCompact B₁ :=
    isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  have hF_uc₁ : UniformContinuousOn F B₁ :=
    hB₁_comp.uniformContinuousOn_of_continuous F.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hF_uc₁
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hF_uc₁ (ε / 15) (by positivity)
  set δ₁' : ℝ := min δ₁ 1
  have hδ₁'_pos : 0 < δ₁' := lt_min hδ₁_pos zero_lt_one
  -- Step 3: Choose `k : ℕ` so `2 * C_F * ((K + 1) * (1 / 2)^k / δ₁') < ε / 15`
  have htend_half :
      Tendsto (fun k : ℕ => 2 * C_F * ((K + 1) * (1 / 2 : ℝ) ^ k / δ₁')) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (((hpow.const_mul (K + 1)).div_const δ₁').const_mul (2 * C_F))
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htend_half) (ε / 15) (by positivity)
  have hk_bound : 2 * C_F * ((K + 1) * (1 / 2 : ℝ) ^ k / δ₁') < ε / 15 := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  -- Define shifted functional `G : (Fin (k + m) → ℝ × ℝ) → ℝ`
  let L : ℕ := k + m
  let tailProj : (Fin L → ℝ × ℝ) → (Fin m → ℝ × ℝ) := fun w j => w ⟨k + j.1, by omega⟩
  have htail_meas : Measurable tailProj := Measurable.of_eval fun j => measurable_pi_apply _
  let G : (Fin L → ℝ × ℝ) → ℝ := fun w => F (tailProj w)
  have hG_meas : Measurable G := F.continuous.measurable.comp htail_meas
  -- Show for all `x ∈ [0, K]`, `|∫ uv, G (limTrajState L x uv).2 ∂unifPairPow L - I_lim| < ε / 5`!
  have hlim_close : ∀ x : ℝ, 0 ≤ x → x ≤ K →
      |(∫ uv, G (limTrajState L x uv).2 ∂(unifPairPow L)) - I_lim| < ε / 5 := by
    intro x hx0 hxK
    -- Use `limitPair_shift_identDistrib k` and `limitPair_traj_integral L`!
    have hI_lim_eq : I_lim =
        ∫ y, (∫ uv, G (limTrajState L y uv).2 ∂(unifPairPow L)) ∂(expMeasure 1) := by
      have hshift : I_lim = ∫ u, F (fun j : Fin m => limitPair (k + j.1) u) ∂limitMeasure := by
        have hid := limitPair_shift_identDistrib k
        have hm_p : Measurable (fun (path : ℕ → ℝ × ℝ) (j : Fin m) => path j.1) :=
          Measurable.of_eval fun j => measurable_pi_apply j.1
        have hcomp_id := (hid.comp hm_p).comp F.continuous.measurable
        exact hcomp_id.integral_eq.symm
      rw [hshift]
      exact limitPair_traj_integral L (fun p => G p.2) (hG_meas.comp measurable_snd)
        ⟨C_F, fun p => hF_bd _⟩
    rw [hI_lim_eq]
    have hInt_x : Integrable (fun uv => G (limTrajState L x uv).2) (unifPairPow L) :=
      Integrable.of_bound ((hG_meas.comp (measurable_snd.comp
        ((measurable_limTrajState L).comp
          (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
        C_F (Filter.Eventually.of_forall fun uv => hF_bd _)
    have hInt_y : Integrable (fun p : ℝ × (Fin L → ℝ × ℝ) => G (limTrajState L p.1 p.2).2)
        ((expMeasure 1).prod (unifPairPow L)) :=
      Integrable.of_bound
        ((hG_meas.comp (measurable_snd.comp (measurable_limTrajState L))).aestronglyMeasurable)
        C_F (Filter.Eventually.of_forall fun p => hF_bd _)
    have hInt_x_prod : Integrable (fun p : ℝ × (Fin L → ℝ × ℝ) => G (limTrajState L x p.2).2)
        ((expMeasure 1).prod (unifPairPow L)) :=
      Integrable.of_bound ((hG_meas.comp (measurable_snd.comp
        ((measurable_limTrajState L).comp
          (measurable_const.prodMk measurable_snd)))).aestronglyMeasurable)
        C_F (Filter.Eventually.of_forall fun p => hF_bd _)
    -- Rewrite the difference as a single integral over `(expMeasure 1).prod (unifPairPow L)`!
    have hdiff_eq : (∫ uv, G (limTrajState L x uv).2 ∂(unifPairPow L)) -
          ∫ y, (∫ uv, G (limTrajState L y uv).2 ∂(unifPairPow L)) ∂(expMeasure 1) =
        ∫ p : ℝ × (Fin L → ℝ × ℝ),
          (G (limTrajState L x p.2).2 - G (limTrajState L p.1 p.2).2)
          ∂((expMeasure 1).prod (unifPairPow L)) := by
      rw [integral_sub hInt_x_prod hInt_y, integral_prod _ hInt_y, integral_prod _ hInt_x_prod]
      simp [integral_const]
    rw [hdiff_eq]
    -- Good set where `tailProj (limTrajState L y uv).2 ∈ B₀` and `|x - y| * ∏ η_i < δ₁'`
    let μP : Measure (ℝ × (Fin L → ℝ × ℝ)) := (expMeasure 1).prod (unifPairPow L)
    let E_box : Set (ℝ × (Fin L → ℝ × ℝ)) :=
      {p | ∀ j : Fin m, ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ≤ M₁ ∧
        0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ∧
        0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ∧
        ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ≤ 1}
    let E_close : Set (ℝ × (Fin L → ℝ × ℝ)) :=
      {p | |x - p.1| * (∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2) < δ₁'}
    let E_uv : Set (ℝ × (Fin L → ℝ × ℝ)) :=
      {p | ∀ i : Fin L, (p.2 i).1 ∈ Ioo (0 : ℝ) 1 ∧ (p.2 i).2 ∈ Ioo (0 : ℝ) 1}
    have hE_uv_ae : ∀ᵐ p ∂μP, p ∈ E_uv := by
      have h1 : ∀ i : Fin L, ∀ᵐ uv ∂(unifPairPow L),
          (uv i).1 ∈ Ioo (0 : ℝ) 1 ∧ (uv i).2 ∈ Ioo (0 : ℝ) 1 := by
        intro i
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin L => unifPair) i
        rw [ae_iff]
        have hpre : {uv : Fin L → ℝ × ℝ | ¬ ((uv i).1 ∈ Ioo (0 : ℝ) 1 ∧ (uv i).2 ∈ Ioo (0 : ℝ) 1)} =
            (fun uv : Fin L → ℝ × ℝ => uv i) ⁻¹' ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)ᶜ) := rfl
        rw [hpre]
        unfold unifPairPow
        rw [hmp.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).compl.nullMeasurableSet]
        exact unifPair_compl_Ioo_eq_zero
      have hall : ∀ᵐ uv ∂(unifPairPow L), ∀ i : Fin L,
          (uv i).1 ∈ Ioo (0 : ℝ) 1 ∧ (uv i).2 ∈ Ioo (0 : ℝ) 1 := ae_all_iff.mpr h1
      rw [ae_iff]
      have hset : {p : ℝ × (Fin L → ℝ × ℝ) | ¬ p ∈ E_uv} =
          Set.univ ×ˢ {uv : Fin L → ℝ × ℝ | ¬ ∀ i : Fin L,
            (uv i).1 ∈ Ioo (0 : ℝ) 1 ∧ (uv i).2 ∈ Ioo (0 : ℝ) 1} := by
        ext ⟨y, uv⟩; simp [E_uv]
      rw [hset, show μP = (expMeasure 1).prod (unifPairPow L) from rfl, Measure.prod_prod,
        ae_iff.mp hall, mul_zero]
    have hE_box_compl : μP.real E_boxᶜ ≤ (m : ℝ) * Real.exp (-M₁) := by
      -- On `E_boxᶜ`, either some `j < m` has `ξ > M₁` or `p ∉` support of `limitPair`!
      -- Use `limitPair_traj_integral`? Better: push forward `μP` to `limitMeasure` via `E_box`!
      -- Each coordinate `(limTrajState L p.1 p.2).2 ⟨k + j, _⟩` has marginal `pairDensity`
      -- (its first coordinate has law `expMeasure 1`, second coordinate is `unif01`)!
      have hsub : E_boxᶜ ⊆ ⋃ j : Fin m,
          {p : ℝ × (Fin L → ℝ × ℝ) |
            ¬ (0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ∧
               ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ≤ M₁ ∧
               0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ∧
               ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ≤ 1)} := by
        intro p hp
        simp only [mem_compl_iff, E_box, mem_ofPred_eq, not_forall] at hp
        rcases hp with ⟨j, hj⟩
        exact mem_iUnion.mpr ⟨j, fun h => hj ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩⟩
      have hbound_j : ∀ j : Fin m,
          μP.real {p : ℝ × (Fin L → ℝ × ℝ) |
            ¬ (0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ∧
               ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ≤ M₁ ∧
               0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ∧
               ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ≤ 1)} ≤
          Real.exp (-M₁) := by
        intro j
        -- Compute this measure via `limitPair_traj_integral` applied to the indicator!
        let S_bad : Set (ℝ × ℝ) := (Icc 0 M₁ ×ˢ Icc 0 1)ᶜ
        have hS_meas : MeasurableSet S_bad := (measurableSet_Icc.prod measurableSet_Icc).compl
        let H_ind : ℝ × (Fin L → ℝ × ℝ) → ℝ := fun q =>
          S_bad.indicator (fun _ => (1 : ℝ)) (q.2 ⟨k + j.1, by omega⟩)
        have hH_meas : Measurable H_ind :=
          (measurable_const.indicator hS_meas).comp ((measurable_pi_apply _).comp measurable_snd)
        have hH_bd : ∀ q, ‖H_ind q‖ ≤ 1 := fun q => by
          unfold H_ind; by_cases h : q.2 ⟨k + j.1, by omega⟩ ∈ S_bad <;> simp [h]
        have hEq_int := limitPair_traj_integral L H_ind hH_meas ⟨1, hH_bd⟩
        have h1 : μP.real {p : ℝ × (Fin L → ℝ × ℝ) |
            (limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩ ∈ S_bad} =
            ∫ x, (∫ uv, H_ind (limTrajState L x uv) ∂(unifPairPow L)) ∂(expMeasure 1) := by
          have hInt_p :
              Integrable (fun p : ℝ × (Fin L → ℝ × ℝ) => H_ind (limTrajState L p.1 p.2)) μP :=
            Integrable.of_bound ((hH_meas.comp (measurable_limTrajState L)).aestronglyMeasurable) 1
              (Filter.Eventually.of_forall fun p => hH_bd _)
          rw [← integral_prod _ hInt_p]
          have hset_eq : (fun p : ℝ × (Fin L → ℝ × ℝ) => H_ind (limTrajState L p.1 p.2)) =
              {p | (limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩ ∈ S_bad}.indicator
                (fun _ => (1 : ℝ)) := by
            funext p
            by_cases h : (limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩ ∈ S_bad <;> simp [H_ind, h]
          have hm_set : MeasurableSet {p : ℝ × (Fin L → ℝ × ℝ) |
              (limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩ ∈ S_bad} :=
            hS_meas.preimage ((measurable_pi_apply _).comp
              (measurable_snd.comp (measurable_limTrajState L)))
          rw [hset_eq, integral_indicator_const _ hm_set, smul_eq_mul, mul_one]
        have h2 : ∫ u, H_ind (xi u L, fun i : Fin L => limitPair i u) ∂limitMeasure =
            limitMeasure.real {u | limitPair (k + j.1) u ∈ S_bad} := by
          have hset_eq : (fun u => H_ind (xi u L, fun i : Fin L => limitPair i u)) =
              {u | limitPair (k + j.1) u ∈ S_bad}.indicator (fun _ => (1 : ℝ)) := by
            funext u; by_cases h : limitPair (k + j.1) u ∈ S_bad <;> simp [H_ind, h]
          have hm_set2 : MeasurableSet {u | limitPair (k + j.1) u ∈ S_bad} :=
            hS_meas.preimage (measurable_limitPair _)
          rw [hset_eq, integral_indicator_const _ hm_set2, smul_eq_mul, mul_one]
        have hset_same : {p : ℝ × (Fin L → ℝ × ℝ) |
            ¬ (0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ∧
               ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ≤ M₁ ∧
               0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ∧
               ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ≤ 1)} =
            {p | (limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩ ∈ S_bad} := by
          ext p; simp [S_bad, Icc, and_assoc]
        rw [hset_same, h1, ← hEq_int, h2]
        -- Bound `limitMeasure.real {u | limitPair (k + j.1) u ∈ S_bad}` using
        -- `HasLaw (limitPair (k + j.1)) (volume.withDensity pairDensity) limitMeasure`!
        have hlaw_pair := (limitPair_hasLaw_pairDensity_and_exp.2 (k + j.1)).map_eq
        have hlaw_xi := (limitPair_hasLaw_pairDensity_and_exp.1 (k + j.1 + 1)).map_eq
        have hsub2 : {u | limitPair (k + j.1) u ∈ S_bad} ⊆
            {u | (limitPair (k + j.1) u).1 < 0} ∪ {u | M₁ < (limitPair (k + j.1) u).1} ∪
            {u | ¬ (limitPair (k + j.1) u).2 ∈ Ioo (0 : ℝ) 1} := by
          intro u hu
          simp only [mem_ofPred_eq, S_bad, mem_compl_iff, mem_prod, mem_Icc,
            not_and_or, not_le] at hu
          rcases hu with (h | h) | (h | h)
          · left; left; exact h
          · left; right; exact h
          · right; intro hIoo; linarith [hIoo.1]
          · right; intro hIoo; linarith [hIoo.2]
        have hnull1 : limitMeasure {u | (limitPair (k + j.1) u).1 < 0} = 0 := by
          have heq : {u | (limitPair (k + j.1) u).1 < 0} =
              (fun u => xi u (k + j.1 + 1)) ⁻¹' Iio 0 := rfl
          rw [heq, ← Measure.map_apply (measurable_xi _) measurableSet_Iio, hlaw_xi]
          exact expMeasure_one_Iio_zero
        have hnull2 : limitMeasure {u | ¬ (limitPair (k + j.1) u).2 ∈ Ioo (0 : ℝ) 1} = 0 := by
          have heq : {u | ¬ (limitPair (k + j.1) u).2 ∈ Ioo (0 : ℝ) 1} =
              (fun u : (ℕ ⊕ ℕ) → ℝ => u (Sum.inr (k + j.1))) ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
          have hlaw_u :
              Measure.map (fun u : (ℕ ⊕ ℕ) → ℝ => u (Sum.inr (k + j.1))) limitMeasure =
                inputLaw (Sum.inr (k + j.1)) :=
            (measurePreserving_eval_infinitePi inputLaw (Sum.inr (k + j.1))).map_eq
          rw [heq, ← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioo.compl, hlaw_u]
          simp [inputLaw, Measure.restrict_apply measurableSet_Ioo.compl]
        have htail_xi : limitMeasure {u | M₁ < (limitPair (k + j.1) u).1} =
            ENNReal.ofReal (Real.exp (-M₁)) := by
          have heq : {u | M₁ < (limitPair (k + j.1) u).1} =
              (fun u => xi u (k + j.1 + 1)) ⁻¹' Ioi M₁ := rfl
          rw [heq, ← Measure.map_apply (measurable_xi _) measurableSet_Ioi, hlaw_xi]
          exact expMeasure_one_Ioi hM₁_pos.le
        have hle_enn : limitMeasure {u | limitPair (k + j.1) u ∈ S_bad} ≤
            ENNReal.ofReal (Real.exp (-M₁)) := by
          calc limitMeasure {u | limitPair (k + j.1) u ∈ S_bad}
              ≤ limitMeasure ({u | (limitPair (k + j.1) u).1 < 0} ∪
                  {u | M₁ < (limitPair (k + j.1) u).1} ∪
                  {u | ¬ (limitPair (k + j.1) u).2 ∈ Ioo (0 : ℝ) 1}) := measure_mono hsub2
            _ ≤ limitMeasure {u | (limitPair (k + j.1) u).1 < 0} +
                  limitMeasure {u | M₁ < (limitPair (k + j.1) u).1} +
                  limitMeasure {u | ¬ (limitPair (k + j.1) u).2 ∈ Ioo (0 : ℝ) 1} := by
                have h1 := measure_union_le (μ := limitMeasure)
                  ({u | (limitPair (k + j.1) u).1 < 0} ∪ {u | M₁ < (limitPair (k + j.1) u).1})
                  {u | ¬ (limitPair (k + j.1) u).2 ∈ Ioo (0 : ℝ) 1}
                have h2 := measure_union_le (μ := limitMeasure) {u | (limitPair (k + j.1) u).1 < 0}
                  {u | M₁ < (limitPair (k + j.1) u).1}
                exact h1.trans (by gcongr)
            _ = ENNReal.ofReal (Real.exp (-M₁)) := by rw [hnull1, hnull2, htail_xi]; simp
        rw [Measure.real, ← ENNReal.toReal_ofReal (Real.exp_nonneg (-M₁))]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      calc μP.real E_boxᶜ
          ≤ μP.real (⋃ j : Fin m, {p : ℝ × (Fin L → ℝ × ℝ) |
              ¬ (0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ∧
                 ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ≤ M₁ ∧
                 0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ∧
                 ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ≤ 1)}) :=
            measureReal_mono hsub
        _ ≤ ∑ j : Fin m, μP.real {p : ℝ × (Fin L → ℝ × ℝ) |
              ¬ (0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ∧
                 ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ≤ M₁ ∧
                 0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ∧
                 ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ≤ 1)} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _j : Fin m, Real.exp (-M₁) := Finset.sum_le_sum fun j _ => hbound_j j
        _ = (m : ℝ) * Real.exp (-M₁) := by simp
    have hE_close_compl : μP.real E_closeᶜ ≤ (K + 1) * (1 / 2 : ℝ) ^ k / δ₁' := by
      -- Markov's inequality on `|x - p.1| * ∏_{i < k} (p.2 i).2`!
      have hInt_exp1 : Integrable (fun y : ℝ => |x - y|) (expMeasure 1) :=
        ((integrable_const x).sub expMeasure_one_id_integrable_and_le.1).norm
      have hInt_exp1_le : ∫ y : ℝ, |x - y| ∂(expMeasure 1) ≤ K + 1 := by
        have h1 := expMeasure_one_id_integrable_and_le.2
        have h2 := expMeasure_one_id_integrable_and_le.1
        have hae_nn : ∀ᵐ y ∂(expMeasure 1), 0 ≤ y := by
          rw [ae_iff]
          have : {y : ℝ | ¬ 0 ≤ y} = Iio 0 := by ext y; simp [not_le]
          rw [this]; exact expMeasure_one_Iio_zero
        calc ∫ y : ℝ, |x - y| ∂(expMeasure 1)
            ≤ ∫ y : ℝ, (x + y) ∂(expMeasure 1) := by
              refine integral_mono_ae hInt_exp1 ((integrable_const x).add h2) ?_
              filter_upwards [hae_nn] with y hy
              rw [abs_le]; constructor <;> linarith
          _ = x + ∫ y : ℝ, y ∂(expMeasure 1) := by
              rw [integral_add (integrable_const x) h2, integral_const]; simp
          _ ≤ K + 1 := by linarith
      have hInt_prod_snd : Integrable (fun uv : Fin L → ℝ × ℝ =>
          ∏ i : Fin k, (uv ⟨i.1, by omega⟩).2) (unifPairPow L) := by
        refine Integrable.of_bound
          ((Finset.measurable_prod _ fun i _ =>
            measurable_snd.comp (measurable_pi_apply _)).aestronglyMeasurable) 1 ?_
        have hfull : ∀ i : Fin L, ∀ᵐ uv ∂(unifPairPow L), (uv i).2 ∈ Ioo (0 : ℝ) 1 := by
          intro i
          have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin L => unifPair) i
          rw [ae_iff]
          have hpre : {uv : Fin L → ℝ × ℝ | ¬ (uv i).2 ∈ Ioo (0 : ℝ) 1} =
              (fun uv : Fin L → ℝ × ℝ => uv i) ⁻¹' (Set.univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) := by
            ext uv; simp
          rw [hpre]
          unfold unifPairPow
          rw [hmp.measure_preimage
            (MeasurableSet.univ.prod measurableSet_Ioo.compl).nullMeasurableSet]
          unfold unifPair unif01
          rw [Measure.prod_prod]
          simp [Measure.restrict_apply measurableSet_Ioo.compl]
        filter_upwards [ae_all_iff.mpr hfull] with uv huv
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (huv _).1.le)]
        exact finset_prod_le_one_real _ _ (fun i _ => (huv _).1.le) (fun i _ => (huv _).2.le)
      have hInt_mul : Integrable (fun p : ℝ × (Fin L → ℝ × ℝ) =>
          |x - p.1| * ∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2) μP :=
        hInt_exp1.mul_prod hInt_prod_snd
      have hae_mul_nn : 0 ≤ᵐ[μP] fun p : ℝ × (Fin L → ℝ × ℝ) =>
          |x - p.1| * ∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2 := by
        filter_upwards [hE_uv_ae] with p hp
        exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => (hp _).2.1.le)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg hae_mul_nn hInt_mul δ₁'
      have hcompl_eq : E_closeᶜ =
          {p : ℝ × (Fin L → ℝ × ℝ) | δ₁' ≤ |x - p.1| * ∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2} := by
        ext p; simp [E_close]
      rw [hcompl_eq, le_div_iff₀' hδ₁'_pos]
      calc δ₁' * μP.real {p | δ₁' ≤ |x - p.1| * ∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2}
          ≤ ∫ p, |x - p.1| * ∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2 ∂μP := hmarkov
        _ = (∫ y, |x - y| ∂(expMeasure 1)) *
              (∫ uv, (∏ i : Fin k, (uv ⟨i.1, by omega⟩).2) ∂(unifPairPow L)) := by
            dsimp only [μP]
            exact integral_prod_mul (fun y : ℝ => |x - y|)
              (fun uv : Fin L → ℝ × ℝ => ∏ i : Fin k, (uv ⟨i.1, by omega⟩).2)
        _ = (∫ y, |x - y| ∂(expMeasure 1)) * (1 / 2 : ℝ) ^ k := by
            rw [unifPairPow_integral_prod_snd L k (by omega)]
        _ ≤ (K + 1) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hInt_exp1_le (by positivity)
    -- Bound the integrand pointwise on `E_box ∩ E_close ∩ E_uv` and by `2 * C_F` outside!
    let E_bad : Set (ℝ × (Fin L → ℝ × ℝ)) := E_boxᶜ ∪ E_closeᶜ
    have hE_bad_meas : MeasurableSet E_bad := by
      have hm1 : MeasurableSet E_box := by
        have hEq : E_box = ⋂ j : Fin m,
            {p : ℝ × (Fin L → ℝ × ℝ) |
              ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ≤ M₁ ∧
              0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).1 ∧
              0 ≤ ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ∧
              ((limTrajState L p.1 p.2).2 ⟨k + j.1, by omega⟩).2 ≤ 1} := by
          ext p; simp [E_box]
        rw [hEq]
        refine MeasurableSet.iInter fun j => ?_
        have hm_j := (measurable_pi_apply (⟨k + j.1, by omega⟩ : Fin L)).comp
          (measurable_snd.comp (measurable_limTrajState L))
        exact (measurableSet_le (measurable_fst.comp hm_j) measurable_const).inter
          ((measurableSet_le measurable_const (measurable_fst.comp hm_j)).inter
          ((measurableSet_le measurable_const (measurable_snd.comp hm_j)).inter
          (measurableSet_le (measurable_snd.comp hm_j) measurable_const)))
      have hm2 : MeasurableSet E_close := by
        have hm_f : Measurable (fun p : ℝ × (Fin L → ℝ × ℝ) =>
            |x - p.1| * ∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2) :=
          (continuous_abs.measurable.comp (measurable_const.sub measurable_fst)).mul
            (Finset.measurable_prod _ fun i _ =>
              measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd))
        exact measurableSet_lt hm_f measurable_const
      exact hm1.compl.union hm2.compl
    have hptwise : ∀ᵐ p ∂μP,
        ‖G (limTrajState L x p.2).2 - G (limTrajState L p.1 p.2).2‖ ≤
          ε / 15 + E_bad.indicator (fun _ => 2 * C_F) p := by
      filter_upwards [hE_uv_ae] with p hp_uv
      by_cases hp_bad : p ∈ E_bad
      · simp only [Set.indicator_of_mem hp_bad]
        calc ‖G (limTrajState L x p.2).2 - G (limTrajState L p.1 p.2).2‖
            ≤ ‖G (limTrajState L x p.2).2‖ + ‖G (limTrajState L p.1 p.2).2‖ := norm_sub_le _ _
          _ ≤ C_F + C_F := add_le_add (hF_bd _) (hF_bd _)
          _ ≤ ε / 15 + 2 * C_F := by linarith
      · simp only [Set.indicator_of_notMem hp_bad, add_zero]
        have hp_box : p ∈ E_box := by
          by_contra h; exact hp_bad (Or.inl h)
        have hp_close : p ∈ E_close := by
          by_contra h; exact hp_bad (Or.inr h)
        have hdist_lt : dist (tailProj (limTrajState L x p.2).2)
            (tailProj (limTrajState L p.1 p.2).2) < δ₁' := by
          rw [dist_pi_lt_iff hδ₁'_pos]
          intro j
          have hsub := (limTrajState_sub L x p.1 p.2).2 ⟨k + j.1, by omega⟩
          rw [Prod.dist_eq, hsub.2, dist_self, max_eq_left dist_nonneg,
            Real.dist_eq, hsub.1, abs_mul]
          have hprod_le : |∏ i : Fin (k + j.1 + 1), (p.2 ⟨i.1, by omega⟩).2| ≤
              ∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2 := by
            rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hp_uv _).2.1.le)]
            have hsplit : ∏ i : Fin (k + j.1 + 1), (p.2 ⟨i.1, by omega⟩).2 =
                (∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2) *
                (∏ i : Fin (j.1 + 1), (p.2 ⟨k + i.1, by omega⟩).2) := by
              have h0 : (∏ i : Fin (k + j.1 + 1), (p.2 ⟨i.1, by omega⟩).2) =
                  ∏ i : Fin (k + (j.1 + 1)), (p.2 ⟨i.1, by omega⟩).2 :=
                Finset.prod_bij (fun (i : Fin (k + j.1 + 1)) _ =>
                    (⟨i.1, by omega⟩ : Fin (k + (j.1 + 1))))
                  (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ h => Fin.ext (congrArg Fin.val h))
                  (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun _ _ => rfl)
              rw [h0, Fin.prod_univ_add]
              rfl
            rw [hsplit]
            exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => (hp_uv _).2.1.le)
              (finset_prod_le_one_real _ _ (fun i _ => (hp_uv _).2.1.le)
                (fun i _ => (hp_uv _).2.2.le))
          calc |x - p.1| * |∏ i : Fin (k + j.1 + 1), (p.2 ⟨i.1, by omega⟩).2|
              ≤ |x - p.1| * ∏ i : Fin k, (p.2 ⟨i.1, by omega⟩).2 :=
                mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
            _ < δ₁' := hp_close
        have hmem_y : tailProj (limTrajState L p.1 p.2).2 ∈ B₁ := by
          intro j _
          have hj := hp_box j
          exact ⟨⟨hj.2.1, by linarith [hj.1]⟩, hj.2.2.1, hj.2.2.2⟩
        have hmem_x : tailProj (limTrajState L x p.2).2 ∈ B₁ := by
          intro j _
          have hj := hp_box j
          have hsub := (limTrajState_sub L x p.1 p.2).2 ⟨k + j.1, by omega⟩
          have hd_j : dist (tailProj (limTrajState L x p.2).2 j)
              (tailProj (limTrajState L p.1 p.2).2 j) < δ₁' :=
            (dist_pi_lt_iff hδ₁'_pos).mp hdist_lt j
          have hd_1 : |(tailProj (limTrajState L x p.2).2 j).1 -
              (tailProj (limTrajState L p.1 p.2).2 j).1| < 1 := by
            have := lt_of_le_of_lt (le_max_left _ _)
              (by simpa [Prod.dist_eq, Real.dist_eq] using hd_j)
            exact lt_of_lt_of_le this (min_le_right _ _)
          have hx_nn : 0 ≤ (tailProj (limTrajState L x p.2).2 j).1 := by
            -- By induction, `limTrajState L x uv` has nonnegative first coord for `x ≥ 0`
            have hnn_all : ∀ (t : ℕ) (z : ℝ) (w : Fin t → ℝ × ℝ), 0 ≤ z →
                (∀ i : Fin t, (w i).1 ∈ Ioo (0 : ℝ) 1 ∧ (w i).2 ∈ Ioo (0 : ℝ) 1) →
                0 ≤ (limTrajState t z w).1 ∧ ∀ i : Fin t, 0 ≤ ((limTrajState t z w).2 i).1 := by
              intro t
              induction t with
              | zero => intro z _ hz _; exact ⟨hz, fun i => Fin.elim0 i⟩
              | succ t iht =>
                intro z w hz hw
                rcases iht z (Fin.init w) hz (fun i => hw i.castSucc) with ⟨ht1, ht2⟩
                have hX : 0 ≤ -Real.log (1 - (w (Fin.last t)).1) := by
                  rw [neg_nonneg]
                  exact Real.log_nonpos (by linarith [(hw (Fin.last t)).1.2])
                    (by linarith [(hw (Fin.last t)).1.1])
                have hlast : 0 ≤ (limStep (limTrajState t z (Fin.init w)).1 (w (Fin.last t))).1 :=
                  mul_nonneg (by linarith) (hw _).2.1.le
                refine ⟨hlast, fun i => Fin.lastCases (by simpa [limTrajState] using hlast)
                  (fun i' => by simpa [limTrajState] using ht2 i') i⟩
            exact (hnn_all L x p.2 hx0 hp_uv).2 ⟨k + j.1, by omega⟩
          have hx_le : (tailProj (limTrajState L x p.2).2 j).1 ≤ M₁ + 1 := by
            have := (abs_lt.mp hd_1).2; linarith [hj.1]
          exact ⟨⟨hx_nn, hx_le⟩, by rw [hsub.2]; exact hj.2.2.1, by rw [hsub.2]; exact hj.2.2.2⟩
        have hF_diff := hδ₁ _ hmem_x _ hmem_y (lt_of_lt_of_le hdist_lt (min_le_left _ _))
        rw [Real.dist_eq] at hF_diff
        exact hF_diff.le
    calc |∫ p, (G (limTrajState L x p.2).2 - G (limTrajState L p.1 p.2).2) ∂μP|
        ≤ ∫ p, ‖G (limTrajState L x p.2).2 - G (limTrajState L p.1 p.2).2‖ ∂μP := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ p, (ε / 15 + E_bad.indicator (fun _ => 2 * C_F) p) ∂μP :=
          integral_mono_ae (hInt_x_prod.sub hInt_y).norm
            ((integrable_const _).add ((integrable_const _).indicator hE_bad_meas)) hptwise
      _ = ε / 15 + 2 * C_F * μP.real E_bad := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_bad_meas),
            integral_const, integral_indicator_const _ hE_bad_meas]
          simp [smul_eq_mul, mul_comm]
      _ ≤ ε / 15 + 2 * C_F * (μP.real E_boxᶜ + μP.real E_closeᶜ) := by
          have := measureReal_union_le (μ := μP) E_boxᶜ E_closeᶜ
          gcongr
      _ ≤ ε / 15 + 2 * C_F * ((m : ℝ) * Real.exp (-M₁) + (K + 1) * (1 / 2 : ℝ) ^ k / δ₁') := by
          gcongr
      _ < ε / 5 := by linarith
  -- Step 4: Now fix `L = k + m`, choose `δ₂ > 0` so `2 * C_F * L * δ₂ < ε / 5`, and `A₀` from
  -- `discTrajState_close_limTrajState`!
  set δ₂ : ℝ := min (1 / 2) (ε / (10 * C_F * ((L : ℝ) + 1)))
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hδ₂_tail : 2 * C_F * ((L : ℝ) * δ₂) < ε / 5 := by
    have h1 : δ₂ ≤ ε / (10 * C_F * ((L : ℝ) + 1)) := min_le_right _ _
    have h2 : 2 * C_F * ((L : ℝ) * δ₂) ≤
        2 * C_F * ((L : ℝ) * (ε / (10 * C_F * ((L : ℝ) + 1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (by positivity)
    have h3 : 2 * C_F * ((L : ℝ) * (ε / (10 * C_F * ((L : ℝ) + 1)))) < ε / 5 := by
      have hden : (0 : ℝ) < 10 * C_F * ((L : ℝ) + 1) := by positivity
      have heq : 2 * C_F * ((L : ℝ) * (ε / (10 * C_F * ((L : ℝ) + 1)))) =
          (ε / 5) * ((L : ℝ) / ((L : ℝ) + 1)) := by field_simp [hC_pos.ne', hden.ne']; ring
      rw [heq]
      have hlt : (L : ℝ) / ((L : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    exact lt_of_le_of_lt h2 h3
  set M₂ : ℝ := -Real.log δ₂
  have hM₂_nn : 0 ≤ M₂ := by
    simp only [M₂, neg_nonneg]
    exact Real.log_nonpos hδ₂_pos.le (le_trans (min_le_left _ _) (by norm_num))
  let B₂ : Set (Fin m → ℝ × ℝ) :=
    Set.univ.pi fun _ : Fin m => Icc (-1) (K + (L : ℝ) * M₂ + 1) ×ˢ Icc (-1) 2
  have hB₂_comp : IsCompact B₂ := isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  have hF_uc₂ : UniformContinuousOn F B₂ :=
    hB₂_comp.uniformContinuousOn_of_continuous F.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hF_uc₂
  obtain ⟨δ_F, hδ_F_pos, hδ_F⟩ := hF_uc₂ (ε / 5) (by positivity)
  set η_step : ℝ := min (δ_F / 2) (1 / 2)
  have hη_step_pos : 0 < η_step := lt_min (half_pos hδ_F_pos) (by norm_num)
  obtain ⟨A₀, hA₀⟩ := discTrajState_close_limTrajState L hK_pos.le hM₂_nn hη_step_pos
  -- Step 5: For `n ≥ k + A₀`, combine `record_traj_integral`, `hA₀`, `hlim_close`, and tightness!
  use k + A₀
  intro n hn
  rw [Real.dist_eq]
  -- Rewrite `∫ ω, F (rescale (record · ω) n)` as `∫ ω, G (rescale (record · ω) (n - k))`
  have hrescale_shift : ∀ ω : Clocks,
      (fun j : Fin m => rescale (fun i => record i ω) n j) =
        tailProj (fun j : Fin L => rescale (fun i => record i ω) (n - k) j) := by
    intro ω; funext j
    simp only [tailProj, rescale]
    have h1 : n - k + (k + j.1) + 1 = n + j.1 + 1 := by omega
    have h2 : n - k + (k + j.1) = n + j.1 := by omega
    rw [h1, h2]
  have hLHS_eq : ∫ ω, F (fun j : Fin m => rescale (fun i => record i ω) n j) ∂treeMeasure =
      ∫ ω, (∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) ∂treeMeasure := by
    simp_rw [hrescale_shift]
    exact record_traj_integral L (n - k) (fun p => G p.2) (hG_meas.comp measurable_snd)
      ⟨C_F, fun p => hF_bd _⟩
  rw [hLHS_eq]
  -- For any `r, a` with `1 ≤ r < a`, `A₀ ≤ a`, `r^2 / a ≤ K`, bound the inner integral difference!
  have hdisc_close : ∀ r a : ℕ, 1 ≤ r → r < a → A₀ ≤ a → (r : ℝ) ^ 2 / (a : ℝ) ≤ K →
      |(∫ uv, G (discTrajState L (r, a) uv).2 ∂(unifPairPow L)) -
        (∫ uv, G (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2 ∂(unifPairPow L))| < 2 * ε / 5 := by
    intro r a hr hra haA hK'
    have hInt_d : Integrable (fun uv => G (discTrajState L (r, a) uv).2) (unifPairPow L) :=
      Integrable.of_bound ((hG_meas.comp (measurable_snd.comp
        (measurable_discTrajState L (r, a)))).aestronglyMeasurable) C_F
        (Filter.Eventually.of_forall fun uv => hF_bd _)
    have hInt_l : Integrable (fun uv => G (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2)
        (unifPairPow L) :=
      Integrable.of_bound ((hG_meas.comp (measurable_snd.comp
        ((measurable_limTrajState L).comp
          (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
        C_F (Filter.Eventually.of_forall fun uv => hF_bd _)
    rw [← integral_sub hInt_d hInt_l]
    let E_good : Set (Fin L → ℝ × ℝ) :=
      {uv | ∀ j : Fin L, (uv j).1 ∈ Ioo (0 : ℝ) (1 - δ₂) ∧ (uv j).2 ∈ Ioo (0 : ℝ) 1}
    have hE_good_meas : MeasurableSet E_good := by
      have hEq : E_good = ⋂ j : Fin L,
          {uv : Fin L → ℝ × ℝ | (uv j).1 ∈ Ioo (0 : ℝ) (1 - δ₂) ∧ (uv j).2 ∈ Ioo (0 : ℝ) 1} := by
        ext uv; simp [E_good]
      rw [hEq]
      exact MeasurableSet.iInter fun j =>
        (measurableSet_Ioo.preimage (measurable_fst.comp (measurable_pi_apply j))).inter
          (measurableSet_Ioo.preimage (measurable_snd.comp (measurable_pi_apply j)))
    have hE_compl_le : (unifPairPow L).real E_goodᶜ ≤ (L : ℝ) * δ₂ := by
      have hsub : E_goodᶜ ⊆ ⋃ j : Fin L,
          {uv : Fin L → ℝ × ℝ |
            ¬ ((uv j).1 ∈ Ioo (0 : ℝ) (1 - δ₂) ∧ (uv j).2 ∈ Ioo (0 : ℝ) 1)} := by
        intro uv huv
        simp only [mem_compl_iff, E_good, mem_ofPred_eq, not_forall] at huv
        rcases huv with ⟨j, hj⟩
        exact mem_iUnion.mpr ⟨j, hj⟩
      calc (unifPairPow L).real E_goodᶜ
          ≤ (unifPairPow L).real (⋃ j : Fin L, {uv : Fin L → ℝ × ℝ |
              ¬ ((uv j).1 ∈ Ioo (0 : ℝ) (1 - δ₂) ∧ (uv j).2 ∈ Ioo (0 : ℝ) 1)}) :=
            measureReal_mono hsub
        _ ≤ ∑ j : Fin L, (unifPairPow L).real {uv : Fin L → ℝ × ℝ |
              ¬ ((uv j).1 ∈ Ioo (0 : ℝ) (1 - δ₂) ∧ (uv j).2 ∈ Ioo (0 : ℝ) 1)} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _j : Fin L, δ₂ := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin L => unifPair) j
            have hpre : {uv : Fin L → ℝ × ℝ |
                  ¬ ((uv j).1 ∈ Ioo (0 : ℝ) (1 - δ₂) ∧ (uv j).2 ∈ Ioo (0 : ℝ) 1)} =
                (fun uv : Fin L → ℝ × ℝ => uv j) ⁻¹'
                  ((Ioo (0 : ℝ) (1 - δ₂) ×ˢ Ioo (0 : ℝ) 1)ᶜ) := rfl
            rw [Measure.real, hpre]
            unfold unifPairPow
            rw [hmp.measure_preimage
              (measurableSet_Ioo.prod measurableSet_Ioo).compl.nullMeasurableSet]
            have hmeas_compl :
                unifPair ((Ioo (0 : ℝ) (1 - δ₂) ×ˢ Ioo (0 : ℝ) 1)ᶜ) = ENNReal.ofReal δ₂ := by
              rw [measure_compl (measurableSet_Ioo.prod measurableSet_Ioo) (measure_ne_top _ _),
                measure_univ]
              unfold unifPair unif01
              rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
                Measure.restrict_apply measurableSet_Ioo]
              have hinter1 : Ioo (0 : ℝ) (1 - δ₂) ∩ Ioo 0 1 = Ioo 0 (1 - δ₂) :=
                inter_eq_left.mpr (Ioo_subset_Ioo_right (by linarith))
              have hinter2 : Ioo (0 : ℝ) 1 ∩ Ioo 0 1 = Ioo 0 1 := inter_self _
              rw [hinter1, hinter2, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
                ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_sub _
                  (by linarith [min_le_left (1 / 2 : ℝ) (ε / (10 * C_F * ((L : ℝ) + 1)))])]
              congr 1; ring
            rw [hmeas_compl, ENNReal.toReal_ofReal hδ₂_pos.le]
        _ = (L : ℝ) * δ₂ := by simp
    have hpt : ∀ uv : Fin L → ℝ × ℝ,
        ‖G (discTrajState L (r, a) uv).2 - G (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2‖ ≤
          ε / 5 + E_goodᶜ.indicator (fun _ => 2 * C_F) uv := by
      intro uv
      by_cases huv : uv ∈ E_good
      · have hnot : uv ∉ E_goodᶜ := not_not.mpr huv
        simp only [Set.indicator_of_notMem hnot, add_zero]
        have huv_cond : ∀ j : Fin L, (uv j).1 ∈ Ioo (0 : ℝ) 1 ∧ (uv j).2 ∈ Ioo (0 : ℝ) 1 ∧
            -Real.log (1 - (uv j).1) ≤ M₂ := by
          intro j
          have hj := huv j
          refine ⟨⟨hj.1.1, lt_trans hj.1.2 (by linarith)⟩, hj.2, ?_⟩
          simp only [M₂, neg_le_neg_iff]
          exact Real.log_le_log hδ₂_pos (by linarith [hj.1.2])
        obtain ⟨_, _, _, _, _, _, hcoords⟩ := hA₀ hr hra haA hK' huv_cond
        have hdist_lt : dist (tailProj (discTrajState L (r, a) uv).2)
            (tailProj (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2) < δ_F := by
          rw [dist_pi_lt_iff hδ_F_pos]
          intro j
          exact lt_of_le_of_lt (hcoords ⟨k + j.1, by omega⟩).1
            (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_F_pos))
        have hmem_l : tailProj (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2 ∈ B₂ := by
          intro j _
          obtain ⟨_, h1, h2, h3, h4⟩ := hcoords ⟨k + j.1, by omega⟩
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        have hmem_d : tailProj (discTrajState L (r, a) uv).2 ∈ B₂ := by
          intro j _
          obtain ⟨hd, h1, h2, h3, h4⟩ := hcoords ⟨k + j.1, by omega⟩
          have hd1 : |(tailProj (discTrajState L (r, a) uv).2 j).1 -
              (tailProj (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2 j).1| ≤ 1 / 2 :=
            le_trans (le_max_left _ _)
              (by simpa [Prod.dist_eq, Real.dist_eq] using le_trans hd (min_le_right _ _))
          have hd2 : |(tailProj (discTrajState L (r, a) uv).2 j).2 -
              (tailProj (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2 j).2| ≤ 1 / 2 :=
            le_trans (le_max_right _ _)
              (by simpa [Prod.dist_eq, Real.dist_eq] using le_trans hd (min_le_right _ _))
          rw [abs_le] at hd1 hd2
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        have hF_d := hδ_F _ hmem_d _ hmem_l hdist_lt
        rw [Real.dist_eq] at hF_d
        exact hF_d.le
      · simp only [Set.indicator_of_mem (show uv ∈ E_goodᶜ from huv)]
        calc ‖G (discTrajState L (r, a) uv).2 - G (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2‖
            ≤ ‖G (discTrajState L (r, a) uv).2‖ +
                ‖G (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2‖ :=
              norm_sub_le _ _
          _ ≤ C_F + C_F := add_le_add (hF_bd _) (hF_bd _)
          _ ≤ ε / 5 + 2 * C_F := by linarith
    calc |∫ uv, (G (discTrajState L (r, a) uv).2 -
            G (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2) ∂(unifPairPow L)|
        ≤ ∫ uv, ‖G (discTrajState L (r, a) uv).2 -
            G (limTrajState L ((r : ℝ) ^ 2 / (a : ℝ)) uv).2‖ ∂(unifPairPow L) := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ uv, (ε / 5 + E_goodᶜ.indicator (fun _ => 2 * C_F) uv) ∂(unifPairPow L) :=
          integral_mono (hInt_d.sub hInt_l).norm
            ((integrable_const _).add ((integrable_const _).indicator hE_good_meas.compl)) hpt
      _ = ε / 5 + 2 * C_F * (unifPairPow L).real E_goodᶜ := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_good_meas.compl),
            integral_const, integral_indicator_const _ hE_good_meas.compl]
          simp [smul_eq_mul, mul_comm]
      _ ≤ ε / 5 + 2 * C_F * ((L : ℝ) * δ₂) := by gcongr
      _ < 2 * ε / 5 := by linarith
  -- Now integrate over `ω`!
  let E_tail : Set Clocks := {ω | K < ((record (n - k) ω).1 : ℝ) ^ 2 / (record (n - k) ω).2}
  have hE_tail_meas : MeasurableSet E_tail := by
    have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
    exact measurableSet_lt measurable_const
      (((hcast.comp (measurable_fst.comp (measurable_record (n - k)))).pow_const 2).div
        (hcast.comp (measurable_snd.comp (measurable_record (n - k)))))
  have hInt_outer : Integrable (fun ω =>
      ∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) treeMeasure := by
    refine Integrable.of_bound
      ((measurable_of_countable (fun z : ℕ × ℕ =>
        ∫ uv, G (discTrajState L z uv).2 ∂(unifPairPow L))).comp
        (measurable_record (n - k))).aestronglyMeasurable C_F
      (Filter.Eventually.of_forall fun ω => by
        calc ‖∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)‖
            ≤ ∫ uv, ‖G (discTrajState L (record (n - k) ω) uv).2‖ ∂(unifPairPow L) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _uv, C_F ∂(unifPairPow L) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun _ => hF_bd _)
          _ = C_F := by simp)
  have hI_lim_bd : ‖I_lim‖ ≤ C_F := by
    calc ‖I_lim‖ ≤ ∫ u, ‖F (fun j : Fin m => limitPair j u)‖ ∂limitMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _u, C_F ∂limitMeasure :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun _ => hF_bd _)
      _ = C_F := by simp
  have hsub_eq : (∫ ω, (∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L))
        ∂treeMeasure) - I_lim =
      ∫ ω, ((∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) - I_lim)
        ∂treeMeasure := by
    rw [integral_sub hInt_outer (integrable_const I_lim), integral_const]; simp
  rw [hsub_eq]
  have hpt_ω : ∀ᵐ ω ∂treeMeasure,
      ‖(∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) - I_lim‖ ≤
        3 * ε / 5 + E_tail.indicator (fun _ => 2 * C_F) ω := by
    filter_upwards [record_ae_valid] with ω hω
    by_cases htail : ω ∈ E_tail
    · simp only [Set.indicator_of_mem htail]
      have h1 : ‖∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)‖ ≤ C_F := by
        calc _ ≤ ∫ uv, ‖G (discTrajState L (record (n - k) ω) uv).2‖ ∂(unifPairPow L) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _uv, C_F ∂(unifPairPow L) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun _ => hF_bd _)
          _ = C_F := by simp
      calc ‖(∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) - I_lim‖
          ≤ ‖∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)‖ + ‖I_lim‖ :=
            norm_sub_le _ _
        _ ≤ C_F + C_F := add_le_add h1 hI_lim_bd
        _ ≤ 3 * ε / 5 + 2 * C_F := by linarith
    · simp only [Set.indicator_of_notMem htail, add_zero]
      have hleK : ((record (n - k) ω).1 : ℝ) ^ 2 / ((record (n - k) ω).2 : ℝ) ≤ K :=
        not_lt.mp htail
      have hr1 := (hω.1 (n - k)).1
      have hra := (hω.1 (n - k)).2.1
      have haA : A₀ ≤ (record (n - k) ω).2 := by
        have := hω.2 (n - k); omega
      have h1 := hdisc_close (record (n - k) ω).1 (record (n - k) ω).2 hr1 hra haA hleK
      have h2 := hlim_close (((record (n - k) ω).1 : ℝ) ^ 2 / ((record (n - k) ω).2 : ℝ))
        (by positivity) hleK
      rw [Real.norm_eq_abs]
      have htri : (∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) - I_lim =
          ((∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) -
            (∫ uv, G (limTrajState L
                (((record (n - k) ω).1 : ℝ) ^ 2 / ((record (n - k) ω).2 : ℝ)) uv).2
              ∂(unifPairPow L))) +
          ((∫ uv, G (limTrajState L
                (((record (n - k) ω).1 : ℝ) ^ 2 / ((record (n - k) ω).2 : ℝ)) uv).2
              ∂(unifPairPow L)) - I_lim) := by ring
      rw [htri]
      exact (abs_add_le _ _).trans (by linarith)
  calc |∫ ω, ((∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) - I_lim)
          ∂treeMeasure|
      ≤ ∫ ω, ‖(∫ uv, G (discTrajState L (record (n - k) ω) uv).2 ∂(unifPairPow L)) - I_lim‖
          ∂treeMeasure := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (3 * ε / 5 + E_tail.indicator (fun _ => 2 * C_F) ω) ∂treeMeasure :=
        integral_mono_ae (hInt_outer.sub (integrable_const _)).norm
          ((integrable_const _).add ((integrable_const _).indicator hE_tail_meas)) hpt_ω
    _ = 3 * ε / 5 + 2 * C_F * treeMeasure.real E_tail := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_tail_meas),
          integral_const, integral_indicator_const _ hE_tail_meas]
        simp [smul_eq_mul, mul_comm]
    _ ≤ 3 * ε / 5 + 2 * C_F * (19 / K) := by
        have := record_ratio_tail_le (n - k) hK_pos
        gcongr
    _ < ε := by linarith

private lemma measurable_rescale_record (n j : ℕ) :
    Measurable (fun ω : Clocks => rescale (fun i => record i ω) n j) := by
  unfold rescale
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  exact (((hcast.comp (measurable_fst.comp (measurable_record (n + j + 1)))).pow_const 2).div
      (hcast.comp (measurable_snd.comp (measurable_record (n + j + 1))))).prodMk
    ((hcast.comp (measurable_snd.comp (measurable_record (n + j)))).div
      (hcast.comp (measurable_snd.comp (measurable_record (n + j + 1)))))

private lemma rescale_tendstoInDistribution (J : Finset ℕ) :
    TendstoInDistribution
      (fun n (ω : Clocks) (j : J) => rescale (fun i => record i ω) n j)
      atTop (fun u (j : J) => limitPair j u) (fun _ => treeMeasure) limitMeasure := by
  let m : ℕ := J.sup id + 1
  have hfin : TendstoInDistribution
      (fun n (ω : Clocks) (j : Fin m) => rescale (fun i => record i ω) n j)
      atTop (fun u (j : Fin m) => limitPair j u) (fun _ => treeMeasure) limitMeasure := by
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n => (Measurable.of_eval fun j : Fin m => measurable_rescale_record n j).aemeasurable)
      (Measurable.of_eval fun j : Fin m => measurable_limitPair j).aemeasurable]
    exact rescale_fin_integral_tendsto m
  let proj : (Fin m → ℝ × ℝ) → (J → ℝ × ℝ) := fun w j =>
    w ⟨j.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)⟩
  have hproj_cont : Continuous proj := continuous_pi fun j => continuous_apply _
  exact hfin.continuous_comp hproj_cont

/-- For source indices $i\ge 1$, the process of rescaled record pairs

$$
\left(R_{n+1+i}^{\,2}/A_{n+1+i},\ A_{n+i}/A_{n+1+i}\right)_{i\ge1}
$$

converges as $n$ tends to infinity on every finite set of coordinates to $(\xi_i,\eta_i)$,
where $\xi_i=(\xi_{i-1}+X_i)\eta_i$. The inputs are jointly independent: $\xi_0$ and the
$X_i$ have rate-one exponential law, and each $\eta_i$ is uniform on $(0,1)$. The limit
is Markov and its path law is invariant under every time shift. Each $\xi_i$ has rate-one
exponential law. The joint density of $(\xi_1,\eta_1)$ at $(s,t)$ is $(s/t^2)\exp(-s/t)$
for $s\ge 0$ and $0<t<1$, and zero elsewhere.

Source: Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive
construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3),
§3, Theorem 2 and (3.6)–(3.7). -/
public theorem record_scaling_limit :
    (∀ J : Finset ℕ, TendstoInDistribution
      (fun n (ω : Clocks) (j : J) => rescale (fun i => record i ω) n j)
      atTop (fun u (j : J) => limitPair j u) (fun _ => treeMeasure) limitMeasure) ∧
    (∀ i, HasLaw (fun u => (limitPair i u).1) (expMeasure 1) limitMeasure) ∧
    HasLaw (limitPair 0) (volume.withDensity pairDensity) limitMeasure ∧
    (∀ d : ℕ, IdentDistrib (fun u j => limitPair (d+j) u) (fun u j => limitPair j u)
      limitMeasure limitMeasure) ∧
    ∃ (κ : Kernel (ℝ × ℝ) (ℝ × ℝ)) (_ : IsMarkovKernel κ),
      HasLaw (fun u j => limitPair j u)
        (markovChainMeasure κ (limitMeasure.map (limitPair 0))) limitMeasure :=
  ⟨rescale_tendstoInDistribution,
   fun i => limitPair_hasLaw_pairDensity_and_exp.1 (i + 1),
   limitPair_hasLaw_pairDensity_and_exp.2 0,
   limitPair_shift_identDistrib,
   ⟨limitPairKernel, inferInstance, limitPair_hasLaw_markovChainMeasure⟩⟩

end WantedExt.Biology.PopulationGenetics.Coalescent.ExternalRecordsWanted
