/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.IBDSegmentLength
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import MathlibExt.Probability.Distributions.GammaInterval

/-!
# IBD sharing under a variable population size

Two haploid genomes are sampled at a site from a population whose haploid size in generation
`g = 1, 2, …` before the present is `N(g) ≥ 1`, eventually constant: `N(g) = N_a` for `g > G`.
In each generation `j ≥ 1` their two lineages find a common parent, an event `C_j` of
probability `1 / N(j)`, independently of the other generations; the generation `g_mrca` of their
most recent common ancestor is the first `j ≥ 1` with `C_j`. Given `g_mrca = g`, the genetic
length (in cM) of the segment they share around the site has the Erlang-2 law of rate `g / 50`
(`IBDSegmentLength.spanningLengthKernel`). Then, following Palamara, Lencz, Darvasi and Pe'er
(2012, Material and Methods),

  `P(g_mrca = g) = (1 / N(g)) ∏_{j=1}^{g-1} (1 - 1 / N(j))`,

and the probability that the shared segment has length in `[u, v]` is a sum `φ₁` over
`g = 1, …, G` and a geometric tail `φ₂` over `g > G`.

## Main results

* `ibdSharing_variableSize`: the law of `g_mrca` and the decomposition `φ₁ + φ₂`.

## Implementation notes

The lineages coalesce in some generation with probability one, since `(1 - 1 / N_a) ^ n → 0`; a
time `g_mrca = 0` stands for the remaining null event. The Erlang-2 integral
`∫_u^v Erl₂(l; g / 50) dl` is written `∫ l in u..v, gammaPDFReal 2 (g / 50) l`, the density of
`gammaMeasure 2 (g / 50)`.

## References

* P. F. Palamara, T. Lencz, A. Darvasi and I. Pe'er, *Length distributions of identity by descent
  reveal fine-scale demographic history*, Am. J. Hum. Genet. 91 (2012), 809–822, Material and
  Methods, "IBD and Demographic History in Wright-Fisher Populations" and "Varying Population
  Size", equations (2), (5) and (6), <https://doi.org/10.1016/j.ajhg.2012.08.030>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Domains.Biology.PopulationGenetics.Coalescent.IBDSegmentLength

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.IBDVariableSize

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- Independent events: the probability of an intersection of events of the family and of
-- complements of events of the family is the product of their probabilities.
private lemma measureReal_biInter {C : ℕ → Set Ω} (hind : iIndepSet C P) (S : Finset ℕ)
    {t : ℕ → Set Ω} (ht : ∀ i ∈ S, t i = C i ∨ t i = (C i)ᶜ) :
    P.real (⋂ i ∈ S, t i) = ∏ i ∈ S, P.real (t i) := by
  rw [measureReal_def, (iIndepSet_iff C P).1 hind S fun i hi => ?_, ENNReal.toReal_prod]
  · rfl
  rcases ht i hi with h | h <;> rw [h]
  · exact MeasurableSpace.measurableSet_generateFrom (mem_singleton _)
  · exact (MeasurableSpace.measurableSet_generateFrom (mem_singleton _)).compl

/-- **IBD sharing under a variable population size.** Let `N(g) ≥ 1` be the haploid population
size in generation `g ≥ 1` before the present, with `N(g) = N_a` for every `g > G`. On a
probability space, let `C_j`, `j ∈ ℕ`, be independent events, `C_j` of probability `1 / N(j)` for
`j ≥ 1` (the two lineages find a common parent in generation `j`); let `g_mrca` be the first
generation of a common ancestor, `g_mrca = g ≥ 1` exactly when no `C_j` with `1 ≤ j < g` occurs
and `C_g` does; and given `g_mrca`, let the genetic length `L` (in cM) of the segment shared
around the site have the Erlang-2 law of rate `g_mrca / 50` (`spanningLengthKernel`). For
`u ≤ v` write `I_g = ∫_u^v Erl₂(l; g / 50) dl`, where `Erl₂(l; g / 50) = gammaPDFReal 2 (g / 50) l`
is the Erlang-2 density of rate `g / 50`. Then for every `g ≥ 1`,

  `P(g_mrca = g) = (1 / N(g)) ∏_{j=1}^{g-1} (1 - 1 / N(j))`,

and for all `u ≤ v`, `P(u ≤ L ≤ v) = φ₁ + φ₂`, where

  `φ₁ = ∑_{g=1}^{G} (∏_{j=1}^{g-1} (1 - 1 / N(j))) (1 / N(g)) I_g`,

  `φ₂ = (1 / N_a) (∏_{j=1}^{G} (1 - 1 / N(j))) ∑_{k ≥ 0} (1 - 1 / N_a) ^ k I_{G+1+k}`.

The source's version: Palamara et al. give "the chance of coalescence" as
`p(g_mrca = g | θ) = (1 / N(g, θ)) ∏_{j=1}^{g-1} (1 - 1 / N(j, θ))` (Equation 5), marginalize
`∫_u^v p(l | θ) dl = ∑_{g=1}^∞ p(g_mrca = g | θ) ∫_u^v p(l | g_mrca = g) dl` (Equation 2), and
for `N(g, θ) = N_a` for all `g > G` write `∫_u^v p(l | θ) dl = ϕ₁ + ϕ₂`, sums over `g = 1, …, G`
and over `g = G + 1, …, ∞` of terms with `∫_u^v Erl₂(l; g / 50) dl`, the second with the factor
`(1 - 1 / N_a) ^ (g - G - 1)` (Equation 6).

Source: P. F. Palamara, T. Lencz, A. Darvasi and I. Pe'er, Am. J. Hum. Genet. 91 (2012),
809–822, read in the PubMed Central version (PMC3487132): Material and Methods, "IBD and
Demographic History in Wright-Fisher Populations", Equation 2, and "Varying Population Size",
Equations 5 and 6. -/
theorem ibdSharing_variableSize [IsProbabilityMeasure P] {N : ℕ → ℝ} {Na : ℝ} {G : ℕ}
    (hN : ∀ j, 1 ≤ j → 1 ≤ N j) (hNa : ∀ g, G < g → N g = Na) {C : ℕ → Set Ω}
    (hC : ∀ j, MeasurableSet (C j)) (hind : iIndepSet C P)
    (hCp : ∀ j, 1 ≤ j → P.real (C j) = (N j)⁻¹) {T : Ω → ℕ}
    (hT : ∀ ω g, 1 ≤ g → (T ω = g ↔ (∀ j ∈ Finset.Ico 1 g, ω ∉ C j) ∧ ω ∈ C g)) {L : Ω → ℝ}
    (hL : HasCondDistrib L (fun ω => (T ω : ℝ)) spanningLengthKernel P) :
    (∀ g, 1 ≤ g → P.real {ω | T ω = g} = (N g)⁻¹ * ∏ j ∈ Finset.Ico 1 g, (1 - (N j)⁻¹)) ∧
    ∀ u v : ℝ, u ≤ v → P.real (L ⁻¹' Icc u v) =
      (∑ g ∈ Finset.Icc 1 G, (∏ j ∈ Finset.Ico 1 g, (1 - (N j)⁻¹)) * (N g)⁻¹ *
          ∫ l in u..v, gammaPDFReal 2 (g / 50) l) +
        Na⁻¹ * (∏ j ∈ Finset.Icc 1 G, (1 - (N j)⁻¹)) *
          ∑' k : ℕ, (1 - Na⁻¹) ^ k * ∫ l in u..v, gammaPDFReal 2 ((G + 1 + k : ℕ) / 50) l := by
  classical
  -- the probabilities of the events and of their complements
  have hinv (j : ℕ) (hj : 1 ≤ j) : 0 ≤ 1 - (N j)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (hN j hj))
  have hcompl (j : ℕ) (hj : 1 ≤ j) : P.real (C j)ᶜ = 1 - (N j)⁻¹ := by
    rw [probReal_compl_eq_one_sub (hC j), hCp j hj]
  have hNa1 : 1 ≤ Na := hNa (G + 1) (by omega) ▸ hN (G + 1) (by omega)
  -- the law of the generation of the most recent common ancestor
  have hset (g : ℕ) (hg : 1 ≤ g) : {ω | T ω = g} =
      ⋂ i ∈ Finset.Ico 1 (g + 1), (if i = g then C g else (C i)ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_Ico, hT ω g hg]
    constructor
    · rintro ⟨hno, hCg⟩ i ⟨hi1, hig⟩
      split_ifs with h
      · exact hCg
      · exact hno i ⟨hi1, by omega⟩
    · intro h
      refine ⟨fun j hj => ?_, by simpa using h g ⟨hg, by omega⟩⟩
      have := h j ⟨hj.1, by omega⟩
      rwa [ite_eq_right hj.2.ne] at this
  have hlaw (g : ℕ) (hg : 1 ≤ g) :
      P.real {ω | T ω = g} = (N g)⁻¹ * ∏ j ∈ Finset.Ico 1 g, (1 - (N j)⁻¹) := by
    rw [hset g hg, measureReal_biInter hind _ fun i _ => by split_ifs with h <;> simp [h],
      Finset.prod_Ico_succ_top hg, ite_eq_left (rfl : g = g), hCp g hg, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.mem_Ico.1 hj).2.ne, hcompl j (Finset.mem_Ico.1 hj).1]
  refine ⟨hlaw, fun u v huv => ?_⟩
  -- with probability one the lineages coalesce: `P(g_mrca = 0) ≤ (1 - 1 / N_a) ^ n` for all `n`
  have hr0 : 0 ≤ 1 - Na⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hNa1)
  have hr1 : 1 - Na⁻¹ < 1 := sub_lt_self _ (inv_pos.2 (by linarith))
  have hzero : P {ω | T ω = 0} = 0 := by
    have hle (n : ℕ) : P.real {ω | T ω = 0} ≤ (1 - Na⁻¹) ^ n := by
      have hsub : {ω | T ω = 0} ⊆ ⋂ i ∈ Finset.Ico (G + 1) (G + 1 + n), (C i)ᶜ := by
        intro ω hω
        simp only [mem_iInter, mem_compl_iff]
        intro i hi hiC
        have hex : ∃ j, 1 ≤ j ∧ ω ∈ C j := ⟨i, by have := (Finset.mem_Ico.1 hi).1; omega, hiC⟩
        have h1 := (Nat.find_spec hex).1
        have := (hT ω _ h1).2 ⟨fun j hj hjC => Nat.find_min hex (Finset.mem_Ico.1 hj).2
          ⟨(Finset.mem_Ico.1 hj).1, hjC⟩, (Nat.find_spec hex).2⟩
        simp only [mem_ofPred_eq] at hω
        omega
      refine (measureReal_mono hsub).trans (le_of_eq ?_)
      rw [measureReal_biInter hind _ fun i _ => Or.inr rfl, Finset.prod_congr rfl fun i hi =>
        by rw [hcompl i (by have := (Finset.mem_Ico.1 hi).1; omega),
          hNa i (by have := (Finset.mem_Ico.1 hi).1; omega)], Finset.prod_const, Nat.card_Ico]
      congr 1
      omega
    have h := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) hle
    exact (measureReal_eq_zero_iff).1 (le_antisymm h measureReal_nonneg)
  -- `g_mrca` is measurable
  have hTm : Measurable T := by
    refine measurable_to_countable' fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : T ⁻¹' {0} = (⋃ g, {ω | T ω = g + 1})ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
          not_exists]
        constructor
        · intro h g
          omega
        · intro h
          by_contra h'
          exact h (T ω - 1) (by omega)
      rw [this]
      refine (MeasurableSet.iUnion fun g => ?_).compl
      rw [hset (g + 1) (by omega)]
      exact Finset.measurableSet_biInter _ fun i _ => by split_ifs <;> simp [hC]
    · rw [show T ⁻¹' {n} = {ω | T ω = n} from rfl, hset n hn]
      exact Finset.measurableSet_biInter _ fun i _ => by split_ifs <;> simp [hC]
  -- the spanning length law is the mixture over `g_mrca` of the Erlang-2 laws
  have hmix : P (L ⁻¹' Icc u v) =
      ∑' n : ℕ, spanningLengthKernel (n : ℝ) (Icc u v) * P {ω | T ω = n} := by
    have hX : Measurable fun ω => (T ω : ℝ) := (measurable_of_countable _).comp hTm
    have h := (hasLaw_map (P := P.map (fun ω => (T ω : ℝ)) ⊗ₘ spanningLengthKernel)
      (X := Prod.snd) measurable_snd.aemeasurable).comp hL
    rw [← Measure.snd, Measure.snd_compProd] at h
    have h' : HasLaw L (spanningLengthKernel ∘ₘ P.map (fun ω => (T ω : ℝ))) P := h
    rw [← Measure.map_apply₀ hL.aemeasurable_snd measurableSet_Icc.nullMeasurableSet, h'.map_eq,
      Measure.bind_apply measurableSet_Icc (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ measurableSet_Icc) hX,
      ← lintegral_map (f := fun n : ℕ => spanningLengthKernel (n : ℝ) (Icc u v))
        (measurable_of_countable _) hTm, lintegral_countable']
    exact tsum_congr fun n => by rw [Measure.map_apply hTm (measurableSet_singleton n)]; rfl
  -- the Erlang-2 probabilities of `[u, v]`
  set I : ℕ → ℝ := fun g => ∫ l in u..v, gammaPDFReal 2 (g / 50) l with hIdef
  have hI (g : ℕ) (hg : 1 ≤ g) : spanningLengthKernel (g : ℝ) (Icc u v) = ENNReal.ofReal (I g) ∧
      0 ≤ I g ∧ I g ≤ 1 := by
    have hr : (0 : ℝ) < g / 50 := by positivity
    have := isProbabilityMeasure_gammaMeasure two_pos hr
    rw [spanningLengthKernel_apply_of_pos (by positivity), show I g = (gammaMeasure 2 (g / 50)).real
      (Icc u v) from (gammaMeasure_real_Icc two_pos hr huv).symm]
    exact ⟨(ofReal_measureReal (measure_ne_top _ _)).symm, measureReal_nonneg, measureReal_le_one⟩
  have hp (g : ℕ) (hg : 1 ≤ g) : 0 ≤ (N g)⁻¹ * ∏ j ∈ Finset.Ico 1 g, (1 - (N j)⁻¹) :=
    mul_nonneg (inv_nonneg.2 (by linarith [hN g hg]))
      (Finset.prod_nonneg fun j hj => hinv j (Finset.mem_Ico.1 hj).1)
  have hterm (g : ℕ) (hg : 1 ≤ g) : spanningLengthKernel (g : ℝ) (Icc u v) * P {ω | T ω = g} =
      ENNReal.ofReal ((∏ j ∈ Finset.Ico 1 g, (1 - (N j)⁻¹)) * (N g)⁻¹ * I g) := by
    rw [(hI g hg).1, ← ofReal_measureReal (measure_ne_top _ _), hlaw g hg,
      ← ENNReal.ofReal_mul (hI g hg).2.1, mul_comm (I g), mul_comm (N g)⁻¹]
  -- the tail `g = G + 1 + k`
  set c : ℝ := Na⁻¹ * ∏ j ∈ Finset.Icc 1 G, (1 - (N j)⁻¹) with hc
  have hc0 : 0 ≤ c := mul_nonneg (inv_nonneg.2 (by linarith))
    (Finset.prod_nonneg fun j hj => hinv j (Finset.mem_Icc.1 hj).1)
  have htail (k : ℕ) : (∏ j ∈ Finset.Ico 1 (G + 1 + k), (1 - (N j)⁻¹)) * (N (G + 1 + k))⁻¹ =
      c * (1 - Na⁻¹) ^ k := by
    have hrest : ∏ j ∈ Finset.Ico (G + 1) (G + 1 + k), (1 - (N j)⁻¹) = (1 - Na⁻¹) ^ k := by
      rw [Finset.prod_congr rfl fun j hj => by
          rw [hNa j (by have := (Finset.mem_Ico.1 hj).1; omega)],
        Finset.prod_const, Nat.card_Ico, show G + 1 + k - (G + 1) = k by omega]
    rw [hNa _ (by omega), ← Finset.prod_Ico_consecutive _ (by omega : 1 ≤ G + 1)
      (by omega : G + 1 ≤ G + 1 + k), hrest, hc, ← Finset.Ico_add_one_right_eq_Icc]
    ring
  have hsum : Summable fun k : ℕ => c * ((1 - Na⁻¹) ^ k * I (G + 1 + k)) :=
    (Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hr0 k) (hI _ (by omega)).2.1)
      (fun k => mul_le_of_le_one_right (pow_nonneg hr0 k) (hI _ (by omega)).2.2)
      (summable_geometric_of_lt_one hr0 hr1)).mul_left c
  -- split the mixture at `G`
  have hfirst : ∑ n ∈ Finset.range (G + 1), spanningLengthKernel (n : ℝ) (Icc u v) *
      P {ω | T ω = n} = ENNReal.ofReal (∑ g ∈ Finset.Icc 1 G,
        (∏ j ∈ Finset.Ico 1 g, (1 - (N j)⁻¹)) * (N g)⁻¹ * I g) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun g hg => mul_nonneg (by
      rw [mul_comm]; exact hp g (Finset.mem_Icc.1 hg).1) (hI g (Finset.mem_Icc.1 hg).1).2.1]
    rw [← Finset.sum_subset (s₁ := Finset.Icc 1 G) (fun g hg => Finset.mem_range.2 (by
        have := (Finset.mem_Icc.1 hg).2; omega)) fun g hg hg' => ?_]
    · exact Finset.sum_congr rfl fun g hg => hterm g (Finset.mem_Icc.1 hg).1
    · have : g = 0 := by
        by_contra h
        exact hg' (Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hg; omega⟩)
      rw [this, hzero, mul_zero]
  have hsecond : ∑' k : ℕ, spanningLengthKernel ((k + (G + 1) : ℕ) : ℝ) (Icc u v) *
      P {ω | T ω = k + (G + 1)} =
        ENNReal.ofReal (c * ∑' k : ℕ, (1 - Na⁻¹) ^ k * I (G + 1 + k)) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hc0
      (mul_nonneg (pow_nonneg hr0 k) (hI _ (by omega)).2.1)) hsum]
    refine tsum_congr fun k => ?_
    rw [show k + (G + 1) = G + 1 + k by omega, hterm _ (by omega), htail k, ← mul_assoc]
  have hsplit : P (L ⁻¹' Icc u v) =
      ENNReal.ofReal (∑ g ∈ Finset.Icc 1 G, (∏ j ∈ Finset.Ico 1 g, (1 - (N j)⁻¹)) * (N g)⁻¹ * I g) +
        ENNReal.ofReal (c * ∑' k : ℕ, (1 - Na⁻¹) ^ k * I (G + 1 + k)) := by
    rw [hmix, ← (CompleteLattice.summable (f := fun k : ℕ =>
      spanningLengthKernel ((k + (G + 1) : ℕ) : ℝ) (Icc u v) *
        P {ω | T ω = k + (G + 1)})).sum_add_tsum_nat_add', hfirst, hsecond]
  rw [measureReal_def, hsplit, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun g hg => mul_nonneg (by
      rw [mul_comm]; exact hp g (Finset.mem_Icc.1 hg).1) (hI g (Finset.mem_Icc.1 hg).1).2.1),
    ENNReal.toReal_ofReal (mul_nonneg hc0 (tsum_nonneg fun k =>
      mul_nonneg (pow_nonneg hr0 k) (hI _ (by omega)).2.1))]

end Domains.Biology.PopulationGenetics.Coalescent.IBDVariableSize
