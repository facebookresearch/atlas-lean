/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.FineMapping
public import MathlibExt.Probability.Independence.FiniteUnion
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral

/-!
# Locus-level colocalization probability

A candidate locus is the intersection of two fine-mapping signal clusters. Each trait has
at most one causal SNP there, encoded by an optional SNP. A shared SNP is a diagonal cell of the
joint posterior; both traits having a signal is a whole block of cells, including its diagonal.
For the non-overlapping-study calculation, the block table takes two inputs: the molecular
signal mass and the conditional GWAS mass from Equation 11. Its aggregate LCP does not require
independence of causal variants or determine their locations within the blocks.

Sources: A. Hukku, M. G. Sampson, F. Luca, R. Pique-Regi and X. Wen, *Analyzing and reconciling
colocalization and transcriptome-wide association studies from the perspective of inferential
reproducibility*, American Journal of Human Genetics 109 (2022), 825–837,
https://doi.org/10.1016/j.ajhg.2022.04.005, Material and methods, Equations 1–12.
-/

@[expose] public section

namespace Biology.StatisticalGenetics.LocusColocalization

open MathlibExt.Biology.StatisticalGenetics.FineMapping

/-- The SNP colocalization probability is the joint posterior mass of `(some i, some i)`.
The finite posterior has at most one causal SNP per trait; `none` means no signal in the locus.

Sources: Hukku et al. (2022), “Variant-level colocalization analysis”,
https://doi.org/10.1016/j.ajhg.2022.04.005. -/
def snpProbability {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι)) (i : ι) : ℝ :=
  P (some i, some i)

/-- For a normalized posterior with at most one causal SNP per trait, the regional
colocalization probability of a finite set `s` is the sum of its disjoint shared-SNP masses.

Sources: Hukku et al. (2022), “Variant-level colocalization analysis”,
https://doi.org/10.1016/j.ajhg.2022.04.005. -/
noncomputable def regionalProbability {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι)) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, snpProbability P i

/-- **Locus-level colocalization probability**: for a normalized posterior on a finite locus
with at most one causal SNP per trait, sum the masses of all ordered causal pairs in `s × s`.
The molecular and GWAS SNPs need not coincide. For the whole intersected cluster take `s = univ`.

Sources: Hukku et al. (2022), “Probabilistic colocalization analysis at the locus level”,
Equations 2–3, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
noncomputable def locusProbability {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι)) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, P (some i, some j)

/-- For a fixed normalized joint posterior with at most one causal SNP per trait, enlarging a
region can only increase its RCP and LCP (weakly).

Sources: derived here from the events in Hukku et al. (2022), Material and methods,
https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem monotone_region {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι)) :
    Monotone (regionalProbability P) ∧ Monotone (locusProbability P) := by
  constructor
  · intro s t h
    exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ ↦ P.weight_nonneg _)
  · intro s t h
    calc locusProbability P s ≤ ∑ i ∈ s, ∑ j ∈ t, P (some i, some j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg h
            (fun j _ _ ↦ P.weight_nonneg _)
      _ ≤ locusProbability P t := Finset.sum_le_sum_of_subset_of_nonneg h
            (fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ P.weight_nonneg _)

/-- For a finite region in a normalized joint posterior with at most one causal SNP per trait,
`0 ≤ RCP ≤ LCP ≤ 1`: the diagonal is contained in the full block, itself part of the posterior.

Sources: Hukku et al. (2022), “Probabilistic colocalization analysis at the locus level”,
https://doi.org/10.1016/j.ajhg.2022.04.005; the endpoint bounds are derived here. -/
theorem probability_bounds {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι)) (s : Finset ι) :
    0 ≤ regionalProbability P s ∧ regionalProbability P s ≤ locusProbability P s ∧
      locusProbability P s ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ ↦ P.weight_nonneg _),
    Finset.sum_le_sum (fun i hi ↦ Finset.single_le_sum (fun j _ ↦ P.weight_nonneg (some i, some j))
      hi), ((monotone_region P).2 (Finset.subset_univ s)).trans ?_⟩
  have h := P.sum_weight
  rw [Fintype.sum_prod_type, Fintype.sum_option] at h
  simp only [Fintype.sum_option, Finset.sum_add_distrib] at h
  unfold locusProbability
  linarith [P.weight_nonneg (none, none),
    Finset.sum_nonneg (s := Finset.univ) (fun (i : ι) _ ↦ P.weight_nonneg (some i, none)),
    Finset.sum_nonneg (s := Finset.univ) (fun (j : ι) _ ↦ P.weight_nonneg (none, some j))]

/-- For a one-SNP region of a normalized joint posterior with at most one causal SNP per trait,
both regional and locus colocalization reduce to that SNP's shared posterior mass, in `[0,1]`.

Sources: derived here from Hukku et al. (2022), “Probabilistic colocalization analysis at the
locus level”, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem singleton_reduction {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι)) (i : ι) :
    regionalProbability P {i} = snpProbability P i ∧ locusProbability P {i} = snpProbability P i ∧
      snpProbability P i ∈ Set.Icc 0 1 := by
  classical
  simpa [regionalProbability, locusProbability, snpProbability] using
    show P (some i, some i) ∈ Set.Icc 0 1 from
      ⟨P.weight_nonneg _, by simpa [locusProbability] using (probability_bounds P {i}).2.2⟩

/-- For a finite region with at most one causal SNP per trait, if every pair of distinct
causal locations in that region has zero posterior mass, then LCP reduces to RCP.

Sources: derived here from the RCP and LCP events of Hukku et al. (2022),
https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem locusProbability_eq_regionalProbability {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι))
    (s : Finset ι) (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → P (some i, some j) = 0) :
    locusProbability P s = regionalProbability P s := by
  classical
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_eq_single_of_mem i hi (h i hi)

/-- For a finite single-signal study, sum the posterior inclusion probabilities of all
non-null SNP states, using normalized prior weights `w` and likelihoods `L`. The null state is
included in the evidence denominator. As in `pip`, division by zero gives zero; probabilities
require nonnegative likelihoods and positive evidence.

Sources: Hukku et al. (2022), Equations 2, 4 and 9, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
noncomputable def signalPipSum {ι : Type*} [Fintype ι]
    (w : PriorWeights (Option ι)) (L : Option ι → ℝ) : ℝ :=
  ∑ i, pip w L (some i)

/-- With a normalized prior on the null and one-SNP states, nonnegative likelihoods and positive
total evidence, the sum of the SNP PIPs lies in `[0,1]` and equals one minus the null posterior.
This applies separately to the molecular study and the GWAS, without a cross-trait assumption.

Sources: Hukku et al. (2022), Equations 2, 4 and 9, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem signalPipSum_spec {ι : Type*} [Fintype ι]
    (w : PriorWeights (Option ι)) (L : Option ι → ℝ)
    (hL : ∀ j, 0 ≤ L j) (hZ : 0 < ∑ j, w j * L j) :
    signalPipSum w L ∈ Set.Icc 0 1 ∧ signalPipSum w L = 1 - pip w L none := by
  have hpos (j) : 0 ≤ pip w L j := div_nonneg (mul_nonneg (w.weight_nonneg j) (hL j)) hZ.le
  have hall : ∑ j, pip w L j = 1 := by
    simp only [pip, normalizedWeightedEvidence, ← Finset.sum_div]
    exact div_self hZ.ne'
  rw [Fintype.sum_option] at hall
  change pip w L none + signalPipSum w L = 1 at hall
  exact ⟨⟨Finset.sum_nonneg (fun i _ ↦ hpos (some i)), by linarith [hpos none]⟩, by linarith⟩

/-- The locus GWAS Bayes factor from the agnostic fine-mapping PIP sum `S` is its posterior
odds times `(1 − π)/(pπ)`, where `p` is the number of SNPs. The statistical formula uses
`p > 0`, `0 < π < 1` and `0 ≤ S < 1`; real division is totalized to zero at zero denominators.

Sources: Hukku et al. (2022), Equation 10, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
noncomputable def locusBayesFactor (p : ℕ) (π S : ℝ) : ℝ := S / (1 - S) * ((1 - π) / (p * π))

/-- On a finite nonempty single-signal GWAS locus, suppose SNP prior weights relative to the
positive null weight are each `π/(1−π)` for `0 < π < 1`. With nonnegative likelihoods and a
positive null likelihood, the BF recovered from the PIPs is the mean one-SNP likelihood divided
by the null likelihood.

Sources: Hukku et al. (2022), Equations 9–10, https://doi.org/10.1016/j.ajhg.2022.04.005;
the exchangeable odds derivation uses the product-prior null weight. -/
theorem locusBayesFactor_eq_likelihood_ratio {ι : Type*} [Fintype ι]
    [Nonempty ι] (w : PriorWeights (Option ι))
    (L : Option ι → ℝ) (π : ℝ) (hπ : 0 < π) (hπ' : π < 1) (h0 : 0 < w none)
    (hL : ∀ j, 0 ≤ L j) (hL0 : 0 < L none)
    (hprior : ∀ i, w (some i) = w none * (π / (1 - π))) :
    locusBayesFactor (Fintype.card ι) π (signalPipSum w L) =
      ((∑ i, L (some i)) / Fintype.card ι) / L none := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hZ : 0 < ∑ j, w j * L j :=
    (mul_pos h0 hL0).trans_le (Finset.single_le_sum
      (fun (j : Option ι) _ ↦ mul_nonneg (w.weight_nonneg j) (hL j)) (Finset.mem_univ none))
  have hs := (signalPipSum_spec w L hL hZ).2
  have hnull : 1 - signalPipSum w L = pip w L none := by linarith
  rw [locusBayesFactor, hnull]
  simp only [signalPipSum, pip, normalizedWeightedEvidence, ← Finset.sum_div]
  change ((∑ i, w (some i) * L (some i)) / _) / (w none * L none / _) * _ = _
  simp_rw [hprior]
  rw [← Finset.mul_sum]
  have hc : 1 - π ≠ 0 := (sub_pos.mpr hπ').ne'
  field_simp [hZ.ne', hc, hπ.ne', h0.ne', hL0.ne', hn.ne']

/-- In any normalized posterior with at most one causal SNP per trait, sum the molecular PIPs
(row marginals) to get the probability `E` of a molecular signal. If `E > 0`, the joint locus
mass factors as `Pr(G signal | E signal) * E`, where the conditional is the positive-positive
block divided by the sum of the positive-positive and positive-null blocks.

Sources: Hukku et al. (2022), Equations 2–4, https://doi.org/10.1016/j.ajhg.2022.04.005;
this chain rule concerns one posterior, without assuming that marginalizing it removes data. -/
theorem locusProbability_factorization {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι))
    (hE : 0 < ∑ i : ι, ∑ g : Option ι, P (some i, g)) :
    let E := ∑ i : ι, ∑ g : Option ι, P (some i, g)
    let L := locusProbability P Finset.univ
    L = L / (L + ∑ i : ι, P (some i, none)) * E := by
  dsimp only
  have h : (∑ i : ι, ∑ g : Option ι, P (some i, g)) =
      locusProbability P Finset.univ + ∑ i : ι, P (some i, none) := by
    simp only [Fintype.sum_option, Finset.sum_add_distrib, locusProbability]
    exact add_comm _ _
  rw [← h, div_mul_cancel₀ _ hE.ne']

/-- With one known eQTL SNP and `n` other SNPs, the odds for exactly one GWAS signal against
none are `πe/(1−πe) + n πne/(1−πne)`. Here `πe` and `πne` are per-SNP GWAS prior probabilities
conditional on molecular causality and noncausality respectively; the odds interpretation uses
independent conditional prior indicators and rates in `[0,1)`. Division by zero is totalized.

Sources: Hukku et al. (2022), Equations 5–7, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
noncomputable def informedPriorOdds (n : ℕ) (πe πne : ℝ) : ℝ :=
  πe / (1 - πe) + n * (πne / (1 - πne))

/-- Given the eQTL position and `n` other SNPs with independent Bernoulli GWAS prior rates
`πe, πne ∈ [0,1)`, the weight of exactly one hit divided by the all-null weight equals the
informed odds. The numerator separates a hit at the eQTL from a hit at any of the `n` others;
for `n = 0` the second term vanishes. The common count of possible eQTL positions cancels.

Sources: Hukku et al. (2022), Equations 5–7, https://doi.org/10.1016/j.ajhg.2022.04.005;
the ratio is derived here. -/
theorem informedPriorOdds_eq_weight_ratio (n : ℕ) {πe πne : ℝ}
    (he : πe ∈ Set.Ico 0 1) (hne : πne ∈ Set.Ico 0 1) :
    informedPriorOdds n πe πne =
      (πe * (1 - πne) ^ n + n * πne * (1 - πe) * (1 - πne) ^ (n - 1)) /
        ((1 - πe) * (1 - πne) ^ n) := by
  have ha := (sub_pos.mpr he.2).ne'
  have hb := (sub_pos.mpr hne.2).ne'
  cases n with
  | zero => simp [informedPriorOdds]
  | succ n =>
    simp only [informedPriorOdds, Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp [ha, hb]

/-- For `n+1` independent SNP indicators with the same GWAS prior rate `0 ≤ π < 1`, the neutral
one-signal odds equal the ratio of the exactly-one weight `(n+1)π(1−π)^n` to the null weight
`(1−π)^(n+1)`.

Sources: derived here from the exchangeable prior in Hukku et al. (2022), Equations 8–10,
https://doi.org/10.1016/j.ajhg.2022.04.005; the null weight is the product over all sites. -/
theorem informedPriorOdds_exchangeable (n : ℕ) {π : ℝ} (hπ : π ∈ Set.Ico 0 1) :
    informedPriorOdds n π π = ((n : ℝ) + 1) * π * (1 - π) ^ n / (1 - π) ^ (n + 1) := by
  have h := (sub_pos.mpr hπ.2).ne'
  rw [informedPriorOdds, pow_succ]
  field_simp [h]
  ring

/-- The conditional probability of a GWAS signal given a molecular signal, from prior odds `O`
and locus Bayes factor `B`, is `OB/(1+OB)`. These inputs are nonnegative in the model.

Sources: Hukku et al. (2022), Equation 11, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
noncomputable def conditionalSignalProbability (O B : ℝ) : ℝ := O * B / (1 + O * B)

/-- For nonnegative single-signal weight `a` and likelihood `L₁`, positive null weight `b` and
null likelihood `L₀`, updating odds `a/b` by `L₁/L₀` is Bayes normalization of the two weights.

Sources: Hukku et al. (2022), Equation 11, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem conditionalSignalProbability_eq_posterior {a b L₁ L₀ : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h₁ : 0 ≤ L₁) (h₀ : 0 < L₀) :
    conditionalSignalProbability (a / b) (L₁ / L₀) = a * L₁ / (b * L₀ + a * L₁) := by
  have hd : 0 < b * L₀ + a * L₁ := add_pos_of_pos_of_nonneg (mul_pos hb h₀) (mul_nonneg ha h₁)
  have hq : 0 < 1 + a / b * (L₁ / L₀) := by positivity
  unfold conditionalSignalProbability
  field_simp [hd.ne', hq.ne', hb.ne', h₀.ne']

/-- For nonnegative informed prior odds and Bayes factor, the updated signal probability lies
in `[0,1)`. It is monotone jointly in the two nonnegative inputs.

Sources: derived here from Hukku et al. (2022), Equation 11,
https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem conditionalSignalProbability_bounds_mono {O B : ℝ} (hO : 0 ≤ O) (hB : 0 ≤ B) :
    conditionalSignalProbability O B ∈ Set.Ico 0 1 ∧
      ∀ O' B', O ≤ O' → B ≤ B' →
        conditionalSignalProbability O B ≤ conditionalSignalProbability O' B' := by
  have hd : 0 < 1 + O * B := by positivity
  refine ⟨⟨div_nonneg (mul_nonneg hO hB) hd.le, (div_lt_one hd).2 (by linarith)⟩, ?_⟩
  intro O' B' hO' hB'
  have hprod := mul_le_mul hO' hB' hB (hO.trans hO')
  apply (div_le_div_iff₀ hd (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (hO.trans hO') (hB.trans hB')))).2
  linarith only [hprod]

/-- At the neutral (cross-trait independent) prior `πe = πne = π`, updating the odds from one
candidate eQTL and `n` other SNPs gives back the original GWAS signal probability `S`. This uses
`0 < π < 1` and `0 ≤ S < 1`, so a locus probability formed with molecular mass `E` is `E*S`.

Sources: derived here from Hukku et al. (2022), Equations 3, 5–11,
https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem conditionalSignalProbability_neutral (n : ℕ) {π S : ℝ}
    (hπ : π ∈ Set.Ioo 0 1) (hS : S ∈ Set.Ico 0 1) :
    conditionalSignalProbability (informedPriorOdds n π π) (locusBayesFactor (n + 1) π S) = S := by
  have hπ0 := hπ.1.ne'
  have hπ1 := (sub_pos.mpr hπ.2).ne'
  have hS1 := (sub_pos.mpr hS.2).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h : informedPriorOdds n π π * locusBayesFactor (n + 1) π S = S / (1 - S) := by
    simp only [informedPriorOdds, locusBayesFactor, Nat.cast_add, Nat.cast_one]
    field_simp [hπ0, hπ1, hS1, hn]
    ring
  rw [conditionalSignalProbability, h]
  have hd : 0 < 1 + S / (1 - S) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hS.1 (sub_nonneg.mpr hS.2.le))
  apply (div_eq_iff hd.ne').2
  field_simp [hS1]
  ring

/-- A cluster posterior for two non-overlapping studies: first use marginal molecular signal
mass `E ∈ [0,1]`, then GWAS signal mass `q ∈ [0,1]` conditional on molecular signal. Given both,
`both` is an arbitrary normalized joint law of the two causal locations, not a product law. Given
only molecular signal, `eOnly` locates it; when it is absent `noE` is the optional GWAS location.
The three block masses are `E*q`, `E*(1-q)`, and `1-E`, respectively.

Sources: Hukku et al. (2022), Equations 2–4 and 11, https://doi.org/10.1016/j.ajhg.2022.04.005;
the within-block laws make the two-stage factorization explicit. -/
noncomputable def clusterPosterior {ι : Type*} [Fintype ι]
    (E q : Set.Icc (0 : ℝ) 1) (both : PriorWeights (ι × ι))
    (eOnly : PriorWeights ι) (noE : PriorWeights (Option ι)) :
    PriorWeights (Option ι × Option ι) where
  weight x := match x with
    | (none, g) => (1 - E.val) * noE g
    | (some i, none) => E.val * (1 - q.val) * eOnly i
    | (some i, some j) => E.val * q.val * both (i, j)
  weight_nonneg := by
    rintro ⟨_ | i, g⟩
    · exact mul_nonneg (sub_nonneg.mpr E.property.2) (noE.weight_nonneg g)
    · cases g with
      | none =>
        exact mul_nonneg (mul_nonneg E.property.1 (sub_nonneg.mpr q.property.2))
          (eOnly.weight_nonneg i)
      | some j => exact mul_nonneg (mul_nonneg E.property.1 q.property.1) (both.weight_nonneg _)
  sum_weight := by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Fintype.sum_option, Finset.sum_add_distrib]
    have hn := noE.sum_weight
    rw [Fintype.sum_option] at hn
    have hb := both.sum_weight
    rw [Fintype.sum_prod_type] at hb
    simp only [← Finset.mul_sum]
    change (1 - E.val) * noE none + (1 - E.val) * (∑ j, noE (some j)) +
      (E.val * (1 - q.val) * (∑ i, eOnly i) + E.val * q.val * (∑ i, ∑ j, both (i, j))) = 1
    rw [← mul_add, hn, eOnly.sum_weight, hb]
    ring

/-- In the two-stage cluster posterior, the full-locus probability is the conditional GWAS signal
probability `q` times the marginal molecular signal probability `E`, both in `[0,1]`, for any
normalized location laws in the three blocks. This includes `E = 0` without conditioning on a
null event. Equations 4 and 9 compute each single-study signal mass as a PIP sum; Equation 11
supplies `q` for the informative prior.

Sources: Hukku et al. (2022), Equations 2–4, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem locusProbability_clusterPosterior {ι : Type*} [Fintype ι]
    (E q : Set.Icc (0 : ℝ) 1) (both : PriorWeights (ι × ι))
    (eOnly : PriorWeights ι) (noE : PriorWeights (Option ι)) :
    locusProbability (clusterPosterior E q both eOnly noE) Finset.univ = q.val * E.val := by
  change (∑ i, ∑ j, E.val * q.val * both (i, j)) = _
  simp only [← Finset.mul_sum, ← Fintype.sum_prod_type, both.sum_weight, mul_one, mul_comm E.val]

/-- **Aggregate LCP identity, conditional on the supplied Equation 11 update.** For a finite
nonempty cluster with null and one-SNP states for each trait, let `E, q ∈ [0,1]` be the two
masses supplied to `clusterPosterior`. Assume `E` equals one minus the molecular null posterior,
and `q` is the Equation 11 update of the one/null odds with rates `πe, πne ∈ [0,1)` by the mean
one-SNP to null GWAS likelihood ratio. The normalized study priors have nonnegative likelihoods,
positive molecular evidence, and positive GWAS null weight and likelihood; each agnostic GWAS
SNP has prior odds `π/(1−π)` relative to the null for `0 < π < 1`. Then the table's full-locus
mass is the molecular PIP sum times the informed update evaluated with the agnostic GWAS PIP sum.
The three normalized within-block location laws are arbitrary, not derived from either study.

Sources: Hukku et al. (2022), Equations 2–11, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem locusProbability_from_fineMapping {ι : Type*} [Fintype ι] [Nonempty ι]
    (wE wG : PriorWeights (Option ι)) (LE LG : Option ι → ℝ)
    (hLE : ∀ j, 0 ≤ LE j) (hZE : 0 < ∑ j, wE j * LE j) (hLG : ∀ j, 0 ≤ LG j)
    (π πe πne : ℝ) (hπ : π ∈ Set.Ioo 0 1) (he : πe ∈ Set.Ico 0 1) (hne : πne ∈ Set.Ico 0 1)
    (hw : 0 < wG none) (h₀ : 0 < LG none) (hprior : ∀ i, wG (some i) = wG none * (π / (1 - π)))
    (E q : Set.Icc (0 : ℝ) 1) (both : PriorWeights (ι × ι)) (eOnly : PriorWeights ι)
    (noE : PriorWeights (Option ι)) (hE : E.val = 1 - pip wE LE none)
    (hq : let n := Fintype.card ι - 1
      let a := πe * (1 - πne) ^ n + n * πne * (1 - πe) * (1 - πne) ^ (n - 1)
      let b := (1 - πe) * (1 - πne) ^ n
      q.val = conditionalSignalProbability (a / b)
        (((∑ i, LG (some i)) / Fintype.card ι) / LG none)) :
    locusProbability (clusterPosterior E q both eOnly noE) Finset.univ =
      conditionalSignalProbability (informedPriorOdds (Fintype.card ι - 1) πe πne)
        (locusBayesFactor (Fintype.card ι) π (signalPipSum wG LG)) * signalPipSum wE LE := by
  rw [locusProbability_clusterPosterior, hE, (signalPipSum_spec wE LE hLE hZE).2,
    locusBayesFactor_eq_likelihood_ratio wG LG π hπ.1 hπ.2 hw hLG h₀ hprior,
    informedPriorOdds_eq_weight_ratio _ he hne, hq]

/-- Suppose a normalized joint posterior `P` has at most one causal SNP per trait and every
cell `(some i, some j)` with `i, j ∈ s` factors as `E (some i) * G (some j)`, for normalized
weights `E` and `G` on null and one-SNP states. The RCP is the sum of the diagonal products;
the LCP is the product of the sums of the two factors over the finite region `s`. These are
factors of the selected block, not necessarily the row and column marginals of `P`.

Sources: derived here from the locus and regional events of Hukku et al. (2022),
https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem probabilities_of_independent_locations {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι))
    (E G : PriorWeights (Option ι)) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, P (some i, some j) = E (some i) * G (some j)) :
    regionalProbability P s = ∑ i ∈ s, E (some i) * G (some i) ∧
      locusProbability P s = (∑ i ∈ s, E (some i)) * ∑ j ∈ s, G (some j) := by
  refine ⟨Finset.sum_congr rfl fun i hi ↦ h i hi i hi, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ h i hi j hj

/-- Replacing the disjoint shared-SNP events by independent ones with the same marginals gives
`1−∏(1−SCP)` no larger than the exact RCP. The locus has a normalized posterior and at most one
causal SNP per trait; no independence assumption is made about those SNPs.

Sources: derived here by comparing the shared-SNP events of Hukku et al. (2022) with the
independent-event product in Equation 1, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem independenceApproximation_le_regionalProbability {ι : Type*} [Fintype ι]
    (P : PriorWeights (Option ι × Option ι)) (s : Finset ι) :
    1 - ∏ i ∈ s, (1 - snpProbability P i) ≤ regionalProbability P s :=
  MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.one_sub_prod_one_sub_le_sum s
    (fun i _ ↦ (singleton_reduction P i).2.2.1) (fun i _ ↦ (singleton_reduction P i).2.2.2)

/-- For a finite matched collection of signal clusters, each with a normalized single-signal
posterior for each trait (jointly distributed within a cluster), the gene-level RCP complement
product is at most the gene-level LCP complement product. The products are probabilities of at
least one event when the regional events, respectively the locus events, are mutually independent
across clusters; no such independence is asserted within a cluster.

Sources: Hukku et al. (2022), Equations 1 and 12, https://doi.org/10.1016/j.ajhg.2022.04.005;
the comparison for a common cluster index set is derived here. -/
theorem geneRegional_le_geneLocus {ι : Type*} [Fintype ι]
    {κ : Type*} (t : Finset κ)
    (P : κ → PriorWeights (Option ι × Option ι)) (s : κ → Finset ι) :
    1 - ∏ k ∈ t, (1 - regionalProbability (P k) (s k)) ≤
      1 - ∏ k ∈ t, (1 - locusProbability (P k) (s k)) := by
  apply sub_le_sub_left
  exact Finset.prod_le_prod₀ (fun k _ ↦ sub_nonneg.mpr (probability_bounds (P k) (s k)).2.2)
    (fun k _ ↦ sub_le_sub_left (probability_bounds (P k) (s k)).2.1 1)

/-- For a gene–tissue pair, the probability of at least one shared-variant signal (GRCP), and
of at least one locus containing both traits' signals (GLCP), are the two failure-complement
products. The finite signal and locus selections may differ. Each local marginal must agree
with its normalized single-signal posterior table, the selected events must be measurable, and
independence is required separately within each event family, not between the two families.

Sources: Hukku et al. (2022), Equations 1 and 12, https://doi.org/10.1016/j.ajhg.2022.04.005. -/
theorem geneColocalizationProbabilities {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (P : κ → PriorWeights (Option ι × Option ι)) (s : κ → Finset ι) (r l : Finset κ)
    (R L : κ → Set Ω) (hr : ProbabilityTheory.iIndepSet R μ) (hl : ProbabilityTheory.iIndepSet L μ)
    (hmr : ∀ k ∈ r, MeasurableSet (R k)) (hml : ∀ k ∈ l, MeasurableSet (L k))
    (hR : ∀ k ∈ r, μ.real (R k) = regionalProbability (P k) (s k))
    (hL : ∀ k ∈ l, μ.real (L k) = locusProbability (P k) (s k)) :
    μ.real (⋃ k ∈ r, R k) = 1 - ∏ k ∈ r, (1 - regionalProbability (P k) (s k)) ∧
      μ.real (⋃ k ∈ l, L k) = 1 - ∏ k ∈ l, (1 - locusProbability (P k) (s k)) := by
  rw [hr.probReal_biUnion_eq_one_sub_prod r hmr, hl.probReal_biUnion_eq_one_sub_prod l hml]
  exact ⟨congrArg (1 - ·) (Finset.prod_congr rfl fun k hk ↦ congrArg (1 - ·) (hR k hk)),
    congrArg (1 - ·) (Finset.prod_congr rfl fun k hk ↦ congrArg (1 - ·) (hL k hk))⟩

end Biology.StatisticalGenetics.LocusColocalization
