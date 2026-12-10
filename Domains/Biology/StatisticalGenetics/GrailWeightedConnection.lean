/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Statistics.MetaAnalysis
import Mathlib.Probability.Independence.InfinitePi

/-!
# GRAIL weighted connection scoring

Minimum similarity ranks, corrected seed p-values, weighted connections and the
continuous-rank and Poisson–gamma approximating null models.

Source: S. Raychaudhuri, R. M. Plenge, E. J. Rossin, A. C. Y. Ng, International
Schizophrenia Consortium, S. M. Purcell, et al., "Identifying relationships among
genomic disease regions: predicting genes at pathogenic SNP associations and rare
deletions", PLoS Genetics 5 (2009), e1000534,
https://doi.org/10.1371/journal.pgen.1000534, Methods "Scoring regions for functional
relatedness" (Steps 1–4) and "Assessing gene relatedness with text-based similarity".
-/

@[expose] public section

namespace WantedExt.Biology.GrailWeightedConnectionWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- The smallest one-based similarity rank in a nonempty seed region. -/
def bestRank {N : ℕ} (ranking : Fin N ≃ Fin N) (seed : Finset (Fin N))
    (hne : seed.Nonempty) : ℕ :=
  seed.inf' hne (fun a => (ranking a).val + 1)

/-- The seed-region correction `1 - (1 - R / N) ^ n_s` of the region's best rank `R`, where `N` is
the number of genes and `n_s` the number of genes in the seed region. -/
noncomputable def seedPValue {N : ℕ} (ranking : Fin N ≃ Fin N)
    (seed : Finset (Fin N)) (hne : seed.Nonempty) : ℝ :=
  1 - (1 - (bestRank ranking seed hne : ℝ) / N) ^ seed.card

/-- Only seed regions sharing no gene with the query are tested. -/
noncomputable def eligibleSeeds {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun s => Disjoint (seeds s) query)

/-- The seed regions connected to a candidate gene: the eligible seed regions (those sharing no gene
with the query) whose seed p-value is strictly below the threshold `pf`. -/
noncomputable def connectedSeeds {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) (hne : ∀ s, (seeds s).Nonempty)
    (ranking : Fin N ≃ Fin N) (pf : ℝ) : Finset (Fin m) := by
  classical
  exact (eligibleSeeds query seeds).filter
    (fun s => seedPValue ranking (seeds s) (hne s) < pf)

/-- The weight `-log (p / pf)` of a connected region with seed p-value `p` and threshold `pf`; the
same formula is used for all real `p` and `pf`, with Lean's conventions `x / 0 = 0`, `log 0 = 0` and
`log x = log |x|` for `x < 0`. -/
noncomputable def connectionWeight (p pf : ℝ) : ℝ :=
  -Real.log (p / pf)

/-- The candidate gene's weighted count `c_g`: the sum, over its connected seed regions, of the
connection weights `-log (p_{g,s} / pf)` of their seed p-values. -/
noncomputable def weightedCount {N m : ℕ} (query : Finset (Fin N))
    (seeds : Fin m → Finset (Fin N)) (hne : ∀ s, (seeds s).Nonempty)
    (ranking : Fin N ≃ Fin N) (pf : ℝ) : ℝ :=
  ∑ s ∈ connectedSeeds query seeds hne ranking pf,
    connectionWeight (seedPValue ranking (seeds s) (hne s)) pf

/-- The law of `n + 1` independent normalized ranks, each uniform on `[0, 1]`: the product of
`n + 1` copies of the uniform (Lebesgue) measure on the unit interval, used in the unrelatedness
approximation. -/
noncomputable def uniformRankLaw (n : ℕ) : Measure (Fin (n + 1) → unitInterval) :=
  Measure.pi (fun _ => (volume : Measure unitInterval))

/-- The minimum-rank correction `1 - (1 - min_i u_i) ^ (n + 1)` of a continuous rank sample `u` of
`n + 1` values in `[0, 1]`. -/
noncomputable def correctedUniformMinimum (n : ℕ)
    (u : Fin (n + 1) → unitInterval) : ℝ :=
  1 - (1 - Finset.univ.inf' (by simp) (fun i => (u i : ℝ))) ^ (n + 1)

/-- A hit count together with independent normalized p-values of connected regions. -/
abbrev NullOutcome := ℕ × (ℕ → unitInterval)

/-- The Poissonized null of mean `μ`: a Poisson hit count of mean `μ`, independent of a sequence of
independent marks, each uniform on `[0, 1]` (the product of the Poisson law of mean `μ` with the
infinite product of uniform measures on the unit interval). -/
noncomputable def poissonUniformNull (μ : ℝ≥0) : Measure NullOutcome :=
  (poissonMeasure μ).prod (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))

/-- The null weight of the `i`-th connected region: the connection weight `-log (p / pf)` of its
p-value `p = pf * u_i`, where `u_i` is its uniform mark. -/
noncomputable def nullWeight (pf : ℝ) (i : ℕ) (ω : NullOutcome) : ℝ :=
  connectionWeight (pf * (ω.2 i : ℝ)) pf

/-- Sum the weights of the sampled number of hits; no hits contribute zero. -/
noncomputable def nullWeightedCount (pf : ℝ) (ω : NullOutcome) : ℝ :=
  ∑ i ∈ Finset.range ω.1, nullWeight pf i ω

/-- A gene's p-value at score `c`: the probability, under the Poissonized null of mean `μ` with
threshold `pf`, that the null weighted count is at least `c`. -/
noncomputable def genePValue (μ : ℝ≥0) (pf c : ℝ) : ℝ :=
  (poissonUniformNull μ).real {ω | c ≤ nullWeightedCount pf ω}

/-- The query-region p-value `1 - (1 - min_{g ∈ q} p_g) ^ n_q` of a nonempty query `q` with `n_q`
genes and gene p-values `p_g`. -/
noncomputable def regionPValue {N : ℕ} (query : Finset (Fin N))
    (hne : query.Nonempty) (pg : Fin N → ℝ) : ℝ :=
  1 - (1 - query.inf' hne pg) ^ query.card

private theorem seed_bounds {N : ℕ} (ranking : Fin N ≃ Fin N)
    (seed : Finset (Fin N)) (hne : seed.Nonempty) :
    0 < seedPValue ranking seed hne ∧ seedPValue ranking seed hne ≤ 1 := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' hne (fun a => (ranking a).val + 1)
  have hN : 0 < N := (Nat.zero_le (ranking a).val).trans_lt (ranking a).isLt
  have hR : 0 < bestRank ranking seed hne := by
    rw [bestRank, he]
    exact Nat.succ_pos _
  have hRN : bestRank ranking seed hne ≤ N := by
    rw [bestRank, he]
    exact Nat.succ_le_iff.mpr (ranking a).isLt
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR' : (0 : ℝ) < bestRank ranking seed hne := by exact_mod_cast hR
  have hRN' : (bestRank ranking seed hne : ℝ) ≤ N := by exact_mod_cast hRN
  have hr0 : 0 < (bestRank ranking seed hne : ℝ) / N := div_pos hR' hN'
  have hr1 : (bestRank ranking seed hne : ℝ) / N ≤ 1 := (div_le_one hN').2 hRN'
  have hc : seed.card ≠ 0 := (Finset.card_pos.mpr hne).ne'
  have hp := pow_lt_one₀ (by linarith : 0 ≤ 1 - (bestRank ranking seed hne : ℝ) / N)
    (by linarith : 1 - (bestRank ranking seed hne : ℝ) / N < 1) hc
  have hp0 := pow_nonneg (by linarith : 0 ≤ 1 - (bestRank ranking seed hne : ℝ) / N) seed.card
  dsimp only [seedPValue]
  constructor <;> linarith

private theorem minimum_uniform (n : ℕ) :
    HasLaw (correctedUniformMinimum n) (volume.restrict (Set.Icc (0 : ℝ) 1))
      (uniformRankLaw n) := by
  classical
  let f : ℝ → ℝ := fun t => 1 - (1 - t) ^ (n + 1)
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f]
  have hmono : StrictMonoOn f (Set.Icc 0 1) := by
    intro a ha b hb hab
    have hp := pow_lt_pow_left₀ (by linarith : 1 - b < 1 - a)
      (by linarith [hb.2] : 0 ≤ 1 - b) (Nat.succ_ne_zero n)
    change (1 - b) ^ (n + 1) < (1 - a) ^ (n + 1) at hp
    dsimp only [f]
    linarith
  have hmin (u : Fin (n + 1) → unitInterval) :
      Finset.univ.inf' (by simp) (fun i => (u i : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.le_inf' (by simp) _ (fun i _ => (u i).property.1), ?_⟩
    exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (n + 1)))).trans (u 0).property.2
  have hb (u : Fin (n + 1) → unitInterval) : correctedUniformMinimum n u ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hmin u
    have hp := pow_le_one₀ (by linarith [h.2] : 0 ≤ 1 - Finset.univ.inf' (by simp)
      (fun i => (u i : ℝ))) (by linarith [h.1] : 1 - Finset.univ.inf' (by simp)
      (fun i => (u i : ℝ)) ≤ 1) (n := n + 1)
    have hp0 := pow_nonneg (by linarith [h.2] : 0 ≤ 1 - Finset.univ.inf' (by simp)
      (fun i => (u i : ℝ))) (n + 1)
    dsimp only [correctedUniformMinimum]
    constructor <;> linarith
  have hmeas : Measurable (correctedUniformMinimum n) := by
    unfold correctedUniformMinimum
    fun_prop
  have : IsProbabilityMeasure (uniformRankLaw n) := by
    unfold uniformRankLaw
    infer_instance
  refine ⟨hmeas.aemeasurable, Measure.ext_of_Ici _ _ fun x => ?_⟩
  rw [Measure.map_apply hmeas measurableSet_Ici]
  by_cases hx0 : x ≤ 0
  · have hp : correctedUniformMinimum n ⁻¹' Set.Ici x = Set.univ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
      exact hx0.trans (hb u).1
    rw [hp, measure_univ, Measure.restrict_apply measurableSet_Ici]
    have he : Set.Ici x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
      ext y
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨hx0.trans h.1, h⟩
    simp [he]
  by_cases hx1 : 1 < x
  · have hp : correctedUniformMinimum n ⁻¹' Set.Ici x = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr (lt_of_le_of_lt (hb u).2 hx1)
    have he : Set.Ici x ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy, _, hy1⟩
      exact (not_le.mpr hx1) (hy.trans hy1)
    rw [hp, measure_empty, Measure.restrict_apply measurableSet_Ici, he, measure_empty]
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(not_le.mp hx0).le, not_lt.mp hx1⟩
  obtain ⟨t, ht, htx⟩ := intermediate_value_Icc (f := f) zero_le_one hf.continuousOn
    (by simpa only [hf0, hf1] using hx)
  let tu : unitInterval := ⟨t, ht⟩
  have hp : correctedUniformMinimum n ⁻¹' Set.Ici x =
      Set.univ.pi (fun _ : Fin (n + 1) => Set.Ici tu) := by
    ext u
    change x ≤ f (Finset.univ.inf' (by simp) (fun i => (u i : ℝ))) ↔
      ∀ i ∈ (Set.univ : Set (Fin (n + 1))), tu ≤ u i
    rw [← htx, hmono.le_iff_le ht (hmin u), Finset.le_inf'_iff]
    simp only [Set.mem_univ, Finset.mem_univ, forall_const]
    rfl
  rw [hp, uniformRankLaw, Measure.pi_pi, Measure.restrict_apply measurableSet_Ici]
  have he : Set.Ici x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc x 1 := by
    ext y
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, hx.1.trans h.1, h.2⟩
  simp only [unitInterval.volume_Ici, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    he, Real.volume_Icc, tu]
  rw [← ENNReal.ofReal_pow (by linarith [ht.2] : 0 ≤ 1 - t)]
  congr 1
  rw [← htx]
  dsimp only [f]
  ring

private theorem log_uniform : HasLaw (fun u : ℝ => -Real.log u) (expMeasure 1)
    (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hscale : HasLaw (fun x : ℝ => (1 / 2 : ℝ) * x) (expMeasure 1)
      (gammaMeasure 1 (1 / 2)) := by
    refine ⟨(by fun_prop), ?_⟩
    simpa [expMeasure] using gammaMeasure_map_const_mul (a := 1) (r := 1 / 2) (c := 1 / 2)
      one_pos (by norm_num) (by norm_num)
  convert hscale.comp
    MathlibExt.Probability.Statistics.MetaAnalysis.hasLaw_neg_two_mul_log_uniform using 1
  ext u
  dsimp only [Function.comp_apply]
  ring

private theorem conditional_marks (μ : ℝ≥0) (k : ℕ)
    (hc : 0 < poissonUniformNull μ {ω | ω.1 = k}) :
    HasLaw Prod.snd (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))
      (cond (poissonUniformNull μ) {ω | ω.1 = k}) := by
  have : IsProbabilityMeasure (poissonUniformNull μ) := by
    unfold poissonUniformNull
    infer_instance
  have hs : {ω : NullOutcome | ω.1 = k} = ({k} : Set ℕ) ×ˢ Set.univ := by
    ext ω
    simp
  have hm : poissonUniformNull μ {ω | ω.1 = k} = poissonMeasure μ {k} := by
    rw [poissonUniformNull, hs, Measure.prod_prod, measure_univ, mul_one]
  have hn : poissonMeasure μ {k} ≠ 0 := by
    rw [← hm]
    exact hc.ne'
  have he : cond (poissonUniformNull μ) {ω | ω.1 = k} =
      (Measure.dirac k).prod
        (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))) := by
    rw [ProbabilityTheory.cond, hm, poissonUniformNull, hs, ← Measure.restrict_prod_eq_prod_univ,
      Measure.restrict_singleton, Measure.prod_smul_left, smul_smul,
      ENNReal.inv_mul_cancel hn (measure_ne_top _ _), one_smul]
  rw [he]
  exact measurePreserving_snd.hasLaw

private theorem conditional_null (μ : ℝ≥0) (pf : ℝ) (hpf : 0 < pf)
    (k : ℕ) (hk : 0 < k) (hc : 0 < poissonUniformNull μ {ω | ω.1 = k}) :
    let Pk := cond (poissonUniformNull μ) {ω | ω.1 = k}
    iIndepFun (fun i : Fin k => nullWeight pf i.val) Pk ∧
      (∀ i : Fin k, HasLaw (nullWeight pf i.val) (expMeasure 1) Pk) ∧
      HasLaw (nullWeightedCount pf) (gammaMeasure (k : ℝ) 1) Pk := by
  classical
  let M := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
  let Pk := cond (poissonUniformNull μ) {ω | ω.1 = k}
  let p : Fin k → NullOutcome → ℝ := fun i ω => (ω.2 i.val : ℝ)
  have : IsProbabilityMeasure (poissonUniformNull μ) := by
    unfold poissonUniformNull
    infer_instance
  have : IsProbabilityMeasure Pk := cond_isProbabilityMeasure hc.ne'
  have hsnd : HasLaw Prod.snd M Pk := conditional_marks μ k hc
  have hU (i : ℕ) : HasLaw (fun u : ℕ → unitInterval => (u i : ℝ))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) M :=
    unitInterval.measurePreserving_coe.hasLaw.comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) i).hasLaw
  have hp (i : Fin k) : HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) Pk :=
    (hU i.val).comp hsnd
  have hindU : iIndepFun (fun i : Fin k => fun u : ℕ → unitInterval => (u i.val : ℝ)) M :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
      (X := fun (_ : ℕ) (u : unitInterval) => (u : ℝ)) (by fun_prop)).precomp
      Fin.val_injective
  have hind : iIndepFun p Pk := (iIndepFun_iff_hasLaw_pi_pi hp).2
    ((hindU.hasLaw_pi (fun (i : Fin k) => hU i.val)).comp hsnd)
  have hw (i : ℕ) : nullWeight pf i = fun ω : NullOutcome => -Real.log (ω.2 i : ℝ) := by
    ext ω
    simp [nullWeight, connectionWeight, hpf.ne']
  have hindw : iIndepFun (fun i : Fin k => nullWeight pf i.val) Pk := by
    simp_rw [hw]
    exact hind.comp (fun (_ : Fin k) (x : ℝ) => -Real.log x) (by fun_prop)
  have hlaw (i : Fin k) : HasLaw (nullWeight pf i.val) (expMeasure 1) Pk := by
    rw [hw]
    exact log_uniform.comp (hp i)
  have hf := MathlibExt.Probability.Statistics.MetaAnalysis.hasLaw_fisherStatistic hk hp hind
  have hscale : HasLaw (fun x : ℝ => (1 / 2 : ℝ) * x) (gammaMeasure (k : ℝ) 1)
      (ProbabilityTheory.chiSquareMeasure (2 * k)) := by
    refine ⟨(by fun_prop), ?_⟩
    have he : ProbabilityTheory.chiSquareMeasure (2 * k) = gammaMeasure (k : ℝ) (1 / 2) := by
      simp only [ProbabilityTheory.chiSquareMeasure, Nat.cast_mul, Nat.cast_ofNat]
      congr 1
      ring
    rw [he]
    simpa using gammaMeasure_map_const_mul (a := (k : ℝ)) (r := 1 / 2) (c := 1 / 2)
      (by exact_mod_cast hk) (by norm_num) (by norm_num)
  refine ⟨hindw, hlaw, (hscale.comp hf).congr ?_⟩
  filter_upwards [ae_cond_mem (measurableSet_eq_fun measurable_fst measurable_const)] with ω hω
  have hωk : ω.1 = k := hω
  simp only [Function.comp_apply, MathlibExt.Probability.Statistics.MetaAnalysis.fisherStatistic]
  rw [nullWeightedCount, hωk, Finset.sum_range]
  simp_rw [hw]
  simp only [Finset.mul_sum, p]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem integer_gamma_tail (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : 0 < c) :
    (gammaMeasure (k : ℝ) 1).real (Set.Ici c) =
      Real.exp (-c) * ∑ j ∈ Finset.range k, c ^ j / j.factorial := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have : NullSingletonClass (gammaMeasure (↑n + 1) 1) := by
    unfold gammaMeasure
    infer_instance
  rw [Nat.cast_succ, measureReal_congr Ioi_ae_eq_Ici.symm]
  simpa only [one_mul] using gammaMeasure_real_Ioi_natCast_add_one n one_pos hc.le

private theorem mixture_tail (μ : ℝ≥0) (pf : ℝ) (hpf : 0 < pf) (c : ℝ) (hc : 0 < c) :
    genePValue μ pf c =
      ∑' k : ℕ, Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (k + 1) / (k + 1).factorial *
        Real.exp (-c) * ∑ j ∈ Finset.range (k + 1), c ^ j / j.factorial := by
  classical
  let P := poissonUniformNull μ
  have : IsProbabilityMeasure P := by
    unfold P poissonUniformNull
    infer_instance
  let E : ℕ → Set NullOutcome := fun k => {ω | ω.1 = k + 1} ∩
    {ω | c ≤ ∑ i ∈ Finset.range (k + 1), nullWeight pf i ω}
  have hmeas (k : ℕ) : MeasurableSet (E k) := by
    apply (measurableSet_eq_fun measurable_fst measurable_const).inter
    apply measurableSet_le measurable_const
    apply Finset.measurable_sum
    intro i _
    unfold nullWeight connectionWeight
    fun_prop
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro ω ⟨hωk, _⟩ ⟨hωl, _⟩
    apply hkl
    exact Nat.add_right_cancel (hωk.symm.trans hωl)
  have he (k : ℕ) : E k = {ω | ω.1 = k + 1} ∩ {ω | c ≤ nullWeightedCount pf ω} := by
    ext ω
    constructor
    · rintro ⟨hk, h⟩
      change ω.1 = k + 1 at hk
      exact ⟨hk, by simpa only [Set.mem_ofPred_eq, nullWeightedCount, hk] using h⟩
    · rintro ⟨hk, h⟩
      change ω.1 = k + 1 at hk
      exact ⟨hk, by simpa only [Set.mem_ofPred_eq, nullWeightedCount, hk] using h⟩
  have hUnion : (⋃ k, E k) = {ω | c ≤ nullWeightedCount pf ω} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact ((he k) ▸ hk).2
    · intro h
      have hn : ω.1 ≠ 0 := by
        intro hn
        have h0 : nullWeightedCount pf ω = 0 := by simp [nullWeightedCount, hn]
        rw [h0] at h
        exact (not_le.mpr hc) h
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact ⟨k, (he k) ▸ ⟨hk, h⟩⟩
  have hfst : HasLaw Prod.fst (poissonMeasure μ) P := measurePreserving_fst.hasLaw
  have hmass (k : ℕ) : P.real {ω | ω.1 = k} =
      Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ k / k.factorial := by
    rw [hfst.measureReal_eq (measurableSet_singleton k)]
    exact poissonMeasure_real_singleton μ k
  have hterm (k : ℕ) : P.real (E k) =
      Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (k + 1) / (k + 1).factorial *
        Real.exp (-c) * ∑ j ∈ Finset.range (k + 1), c ^ j / j.factorial := by
    by_cases hn : P {ω | ω.1 = k + 1} = 0
    · have hz : P (E k) = 0 := by
        apply le_antisymm _ zero_le
        calc P (E k) ≤ P {ω | ω.1 = k + 1} := measure_mono (Set.inter_subset_left)
          _ = 0 := hn
      have hm0 : Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (k + 1) / (k + 1).factorial = 0 := by
        rw [← hmass, measureReal_def, hn, ENNReal.toReal_zero]
      simp only [measureReal_def, hz, ENNReal.toReal_zero, hm0, zero_mul]
    have hp : 0 < P {ω | ω.1 = k + 1} := bot_lt_iff_ne_bot.mpr hn
    have hC := (conditional_null μ pf hpf (k + 1) (Nat.succ_pos k) hp).2.2
    have hmul := cond_mul_eq_inter (s := {ω : NullOutcome | ω.1 = k + 1})
      (measurableSet_eq_fun measurable_fst measurable_const)
      {ω | c ≤ nullWeightedCount pf ω} P
    calc
      P.real (E k) = (ProbabilityTheory.cond P {ω | ω.1 = k + 1}).real
          ({ω | c ≤ nullWeightedCount pf ω}) * P.real ({ω | ω.1 = k + 1}) := by
        rw [he, measureReal_def, ← hmul, ENNReal.toReal_mul]
        rfl
      _ = (gammaMeasure ((k + 1 : ℕ) : ℝ) 1).real (Set.Ici c) *
          P.real {ω | ω.1 = k + 1} := by
        rw [hC.measureReal_eq measurableSet_Ici]
        rfl
      _ = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (k + 1) / (k + 1).factorial *
          Real.exp (-c) * ∑ j ∈ Finset.range (k + 1), c ^ j / j.factorial := by
        rw [integer_gamma_tail (k + 1) (Nat.succ_pos k) c hc, hmass]
        ring
  change P.real {ω | c ≤ nullWeightedCount pf ω} = _
  rw [← hUnion, measureReal_def, measure_iUnion hdis hmeas,
    ENNReal.tsum_toReal_eq (fun k => measure_ne_top P (E k))]
  exact tsum_congr hterm

/-- **GRAIL weighted connection scoring and its Poisson–gamma null.**
The genome has `N` genes, with each candidate's similarity ordering encoded by a
permutation and ranks numbered from `1` to `N`. In GRAIL these orderings come from
correlations of averaged inverse-document-frequency-weighted abstract word vectors.
Seed and query regions are nonempty finite sets of genome genes. Seeds sharing a
gene with the query are excluded from observed scoring; `N_SEED = m` is the number
of all given seed regions, including those excluded for this query.
For every eligible seed, use its minimum rank and the correction
`1 - (1 - R / N)^n_s`. A seed is connected exactly when this is below `pf`,
and contributes the nonnegative weight `-log (p / pf)`. GRAIL uses `pf = 0.1`.

The source calls unrelated seed p-values approximately uniform and the hit count
approximately Poisson. The probability clauses state exact identities in its
continuous-rank and Poissonized approximating models, rather than an exact law for
finite genomic ranks or a quantitative approximation bound not supplied by the source.
The continuous minimum correction is uniform. Given a positive-probability event of
`k > 0` hits in the Poissonized model of mean `μ = m * pf`, the logarithmic
weights are independent standard exponentials and their sum has shape-`k`, rate-`1`
gamma law. Its integer-shape upper tail yields the displayed Poisson–gamma series
for positive scores. Zero hits have an empty sum; the gene tail is also defined at zero.
The query correction is `1 - (1 - min_g p_g)^n_q`, and a minimizing gene is its candidate.
Nonempty regions and positive conditioning probability supply the background conditions
needed for minima and conditional laws. Independence belongs to the approximating model.

Source: S. Raychaudhuri, R. M. Plenge, E. J. Rossin, A. C. Y. Ng, International
Schizophrenia Consortium, S. M. Purcell, et al., "Identifying relationships among
genomic disease regions: predicting genes at pathogenic SNP associations and rare
deletions", PLoS Genetics 5 (2009), e1000534,
https://doi.org/10.1371/journal.pgen.1000534, Methods "Scoring regions for functional
relatedness" (Steps 1–4) and "Assessing gene relatedness with text-based similarity". -/
public theorem grail_weighted_connection_null (N m : ℕ)
    (query : Finset (Fin N)) (hq : query.Nonempty)
    (seeds : Fin m → Finset (Fin N)) (hs : ∀ s, (seeds s).Nonempty)
    (ranking : Fin N → (Fin N ≃ Fin N)) (pf : ℝ≥0)
    (hpf : 0 < pf) (hpf_one : pf < 1) :
    let μ : ℝ≥0 := (m : ℝ≥0) * pf
    let P := poissonUniformNull μ
    let cg := fun g => weightedCount query seeds hs (ranking g) pf
    let pg := fun g => genePValue μ pf (cg g)
    (∀ g ∈ query, ∀ s ∈ eligibleSeeds query seeds,
      (∃ a ∈ seeds s,
        bestRank (ranking g) (seeds s) (hs s) = (ranking g a).val + 1 ∧
        ∀ b ∈ seeds s, bestRank (ranking g) (seeds s) (hs s) ≤ (ranking g b).val + 1) ∧
      seedPValue (ranking g) (seeds s) (hs s) =
        1 - (1 - (bestRank (ranking g) (seeds s) (hs s) : ℝ) / N) ^ (seeds s).card ∧
      0 < seedPValue (ranking g) (seeds s) (hs s) ∧
      seedPValue (ranking g) (seeds s) (hs s) ≤ 1) ∧
    (∀ g ∈ query, ∀ s : Fin m,
      s ∈ connectedSeeds query seeds hs (ranking g) pf ↔
        Disjoint (seeds s) query ∧ seedPValue (ranking g) (seeds s) (hs s) < pf) ∧
    (∀ g ∈ query,
      (∀ s ∈ connectedSeeds query seeds hs (ranking g) pf,
        0 ≤ connectionWeight (seedPValue (ranking g) (seeds s) (hs s)) pf) ∧
      0 ≤ cg g ∧
      cg g = ∑ s ∈ connectedSeeds query seeds hs (ranking g) pf,
        -Real.log (seedPValue (ranking g) (seeds s) (hs s) / pf)) ∧
    (∀ n : ℕ, HasLaw (correctedUniformMinimum n)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (uniformRankLaw n)) ∧
    HasLaw Prod.fst (poissonMeasure μ) P ∧
    (∀ k : ℕ, P.real {ω | ω.1 = k} = Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ k / k.factorial) ∧
    (∀ k : ℕ, 0 < k → 0 < P {ω | ω.1 = k} →
      let Pk := cond P {ω | ω.1 = k}
      iIndepFun (fun i : Fin k => nullWeight pf i.val) Pk ∧
      (∀ i : Fin k, HasLaw (nullWeight pf i.val) (expMeasure 1) Pk) ∧
      HasLaw (nullWeightedCount pf) (gammaMeasure (k : ℝ) 1) Pk) ∧
    (∀ k : ℕ, 0 < k → ∀ c : ℝ, 0 < c →
      (gammaMeasure (k : ℝ) 1).real (Set.Ici c) =
        Real.exp (-c) * ∑ j ∈ Finset.range k, c ^ j / j.factorial) ∧
    (∀ c : ℝ, 0 < c → genePValue μ pf c =
      ∑' k : ℕ, Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (k + 1) / (k + 1).factorial *
        Real.exp (-c) * ∑ j ∈ Finset.range (k + 1), c ^ j / j.factorial) ∧
    (∀ g ∈ query, 0 < cg g → pg g =
      ∑' k : ℕ, Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (k + 1) / (k + 1).factorial *
        Real.exp (-(cg g)) * ∑ j ∈ Finset.range (k + 1), (cg g) ^ j / j.factorial) ∧
    (∃ candidate ∈ query,
      (∀ g ∈ query, pg candidate ≤ pg g) ∧
      pg candidate = query.inf' hq pg ∧
      regionPValue query hq pg = 1 - (1 - pg candidate) ^ query.card)
    := by
  classical
  dsimp only
  set μ : ℝ≥0 := (m : ℝ≥0) * pf
  have hpf_bounds : 0 < (pf : ℝ) ∧ (pf : ℝ) < 1 := by
    exact_mod_cast And.intro hpf hpf_one
  have hpfr := hpf_bounds.1
  have hconn (g : Fin N) (s : Fin m) :
      s ∈ connectedSeeds query seeds hs (ranking g) pf ↔
        Disjoint (seeds s) query ∧ seedPValue (ranking g) (seeds s) (hs s) < pf := by
    simp [connectedSeeds, eligibleSeeds]
  have hweight (g : Fin N) (s : Fin m)
      (h : s ∈ connectedSeeds query seeds hs (ranking g) pf) :
      0 ≤ connectionWeight (seedPValue (ranking g) (seeds s) (hs s)) pf := by
    have hp := (seed_bounds (ranking g) (seeds s) (hs s)).1
    have ht := (hconn g s).1 h |>.2
    exact neg_nonneg.mpr (Real.log_nonpos (div_nonneg hp.le hpfr.le)
      ((div_le_one hpfr).2 ht.le))
  have hfst : HasLaw Prod.fst (poissonMeasure μ) (poissonUniformNull μ) :=
    measurePreserving_fst.hasLaw
  have hmass (k : ℕ) : (poissonUniformNull μ).real {ω | ω.1 = k} =
      Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ k / k.factorial := by
    rw [hfst.measureReal_eq (measurableSet_singleton k)]
    exact poissonMeasure_real_singleton μ k
  have hmix := mixture_tail μ pf hpfr
  refine ⟨?_, ?_, ?_, minimum_uniform, hfst, hmass,
    conditional_null μ pf hpfr, integer_gamma_tail, hmix, ?_, ?_⟩
  · intro g _ s _
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' (hs s)
      (fun a => (ranking g a).val + 1)
    refine ⟨⟨a, ha, he, fun b hb => ?_⟩, rfl, seed_bounds _ _ _⟩
    exact Finset.inf'_le _ hb
  · intro g _ s
    exact hconn g s
  · intro g _
    refine ⟨hweight g, Finset.sum_nonneg (fun s h => hweight g s h), rfl⟩
  · intro g _ hg
    exact hmix _ hg
  · obtain ⟨g, hg, he⟩ := Finset.exists_mem_eq_inf' hq
      (fun g => genePValue μ pf (weightedCount query seeds hs (ranking g) pf))
    refine ⟨g, hg, ?_, he.symm, ?_⟩
    · intro b hb
      rw [← he]
      exact Finset.inf'_le _ hb
    · rw [regionPValue, ← he]

end WantedExt.Biology.GrailWeightedConnectionWanted
