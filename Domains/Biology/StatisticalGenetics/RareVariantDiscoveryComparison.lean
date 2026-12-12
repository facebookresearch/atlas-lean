/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantDiscovery
public import MathlibExt.Probability.Distributions.PoissonBinomial

/-!
# Comparing rare-variant discovery probabilities

Wendl and Wilson's single-genome events and their exact cohort tails are formalized in
`Domains.Biology.StatisticalGenetics.RareVariantDiscovery.binomial_discovery_probability`.
Here we compare two studies, without requiring them to share a probability space. At the same
variant frequency and coverage probability, calling a genotype is no more probable than calling
an allele. The ordering persists for discovery if the allele study samples at least as many
individuals and requires no more detections. The comparison holds at fixed coverage probability;
it does not assume that coverage stays fixed when a sequencing budget is divided among more genomes.

Source: M. C. Wendl and R. K. Wilson, “The theory of discovering rare variants via DNA
sequencing”, BMC Genomics 10 (2009), 485, Theorems 1 and 2.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.StatisticalGenetics.RareVariantDiscoveryComparison

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.RareVariantDiscovery

/-- For frequency `φ` and coverage probability `c` in `[0,1]`, the one-genome genotype and
allele detection probabilities of Wendl and Wilson (2009, Theorems 1–2) satisfy
`0 ≤ φ c² ≤ 2φc − φ²c² ≤ 1`. The inequalities are derived here; the source gives only the two
probabilities. -/
theorem detection_bounds {φ c : ℝ} (hφ : φ ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    0 ≤ φ * c ^ 2 ∧ φ * c ^ 2 ≤ 2 * φ * c - φ ^ 2 * c ^ 2 ∧
      2 * φ * c - φ ^ 2 * c ^ 2 ≤ 1 := by
  have hpc : φ * c ≤ 1 := calc
    φ * c ≤ 1 * c := mul_le_mul_of_nonneg_right hφ.2 hc.1
    _ ≤ 1 := by simpa using hc.2
  refine ⟨mul_nonneg hφ.1 (sq_nonneg c), ?_, ?_⟩
  · nlinarith only [mul_nonneg (mul_nonneg hφ.1 hc.1)
      (add_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hpc))]
  · nlinarith only [sq_nonneg (1 - φ * c)]

/-- For `σ` mutually independent measurable Bernoulli detection indicators of common parameter
`p`, the probability of at least `N` detections is the inclusive binomial upper tail.
Wendl and Wilson (2009, Theorems 1–2, Eq. 3) give this tail as the discovery probability of
their detection counts; the statement for general indicators is derived here. -/
theorem iid_discovery_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℕ} {D : Fin σ → Ω → ℕ} {p : ℝ}
    (hD : ∀ i, IsBernoulliRV (D i) P p) (hind : iIndepFun D P)
    (hmeas : ∀ i, Measurable (D i)) (N : ℕ) :
    P.real {ω | N ≤ ∑ i, D i ω} =
      ∑ k ∈ Finset.Icc N σ, (σ.choose k : ℝ) * p ^ k * (1 - p) ^ (σ - k) :=
  (measure_le_sum_eq_poissonBinomialTail (p := fun _ => p) hD hind hmeas N).trans
    (poissonBinomialTail_const σ N p)

/-- A binomial mass and tail for the number of occurring events give the same law and tail for
 the sum of their indicators (the detection count of Wendl and Wilson 2009, Theorems 1–2). -/
private theorem hasLaw_detectionCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℕ} (D : Fin σ → Set Ω) (hD : ∀ i, MeasurableSet (D i))
    (q : unitInterval) (hmass : ∀ k, P.real {ω | {i | ω ∈ D i}.ncard = k} =
      (σ.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (σ - k))
    (htail : ∀ N, P.real {ω | N ≤ {i | ω ∈ D i}.ncard} = binomTail σ N q) :
    let K := fun ω => ∑ i, (D i).indicator (1 : Ω → ℕ) ω
    HasLaw K (binomial σ q) P ∧ ∀ N, P.real {ω | N ≤ K ω} = binomTail σ N q := by
  classical
  intro K
  have hcount (ω : Ω) : {i | ω ∈ D i}.ncard = K ω := by
    dsimp only [K]
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    simp [Set.indicator_apply]
  refine ⟨?_, fun N => by simpa only [hcount] using htail N⟩
  have hm : Measurable K := Finset.measurable_sum _ fun i _ => measurable_const.indicator (hD i)
  refine ⟨hm.aemeasurable, Measure.ext_of_singleton fun k => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton k), binomial_singleton, ← hmass k,
    ofReal_measureReal]
  congr 1
  ext ω
  simp [hcount]

/-- **Binomial law of the rare-allele detection count.** Let $\varphi, c \in [0, 1]$, and let
$A_{ij}$ (chromosome $j$ of sample $i$ carries the allele) and $C_{ij}$ (it is covered at the
variant), for $i < \sigma$ and $j \in \{0, 1\}$, be measurable events, mutually independent
under a measure $P$, with $P(A_{ij}) = \varphi$ and $P(C_{ij}) = c$. Let
$D_i = (A_{i0} \cap C_{i0}) \cup (A_{i1} \cap C_{i1})$, $q = 2\varphi c - \varphi^2 c^2$ and
$K = \sum_{i < \sigma} \mathbf{1}_{D_i}$. Then $P(D_i) = q$ for every $i$, $q \in [0, 1]$, $K$
has law $\operatorname{Bin}(\sigma, q)$ under $P$, and for every $N \in \mathbb{N}$,
$P(K \ge N) = \sum_{k=N}^{\sigma} \binom{\sigma}{k} q^k (1 - q)^{\sigma - k}$. Derived here from
the rare-allele part of `binomial_discovery_probability`, which gives the law as a mass function.

Source: M. C. Wendl and R. K. Wilson, BMC Genomics 10 (2009), 485, Theorem 1 (Eqs. 1 and 3)
and its proof; the bound $q \in [0, 1]$ is derived here. -/
theorem allele_detection_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ : ℕ}
    (φ c : unitInterval) (A C : Fin σ → Fin 2 → Set Ω)
    (hA : ∀ i j, MeasurableSet (A i j)) (hC : ∀ i j, MeasurableSet (C i j))
    (hind : iIndepSet (Sum.elim (Function.uncurry A) (Function.uncurry C)) P)
    (hφ : ∀ i j, P.real (A i j) = φ) (hc : ∀ i j, P.real (C i j) = c) :
    let D := fun i => (A i 0 ∩ C i 0) ∪ (A i 1 ∩ C i 1)
    let q := 2 * (φ : ℝ) * c - (φ : ℝ) ^ 2 * (c : ℝ) ^ 2
    let K := fun ω => ∑ i, (D i).indicator (1 : Ω → ℕ) ω
    (∀ i, P.real (D i) = q) ∧ ∃ hq : q ∈ Set.Icc 0 1,
      HasLaw K (binomial σ ⟨q, hq⟩) P ∧ ∀ N, P.real {ω | N ≤ K ω} = binomTail σ N q := by
  intro D q K
  have := hind.isProbabilityMeasure
  obtain ⟨hdet, hmass, htail⟩ := (binomial_discovery_probability P σ φ c).1 A C hA hC hind hφ hc
  obtain ⟨hg, hga, ha⟩ := detection_bounds φ.2 c.2
  refine ⟨hdet, ⟨hg.trans hga, ha⟩, hasLaw_detectionCount D (fun i => ?_) _ hmass htail⟩
  exact ((hA i 0).inter (hC i 0)).union ((hA i 1).inter (hC i 1))

/-- **Binomial law of the rare-genotype detection count.** Let $\varphi, c \in [0, 1]$, and let
$G_i$ (sample $i$ has the genotype) and $C_{ij}$ (its chromosome $j$ is covered at the
variant), for $i < \sigma$ and $j \in \{0, 1\}$, be measurable events, mutually independent
under a measure $P$, with $P(G_i) = \varphi$ and $P(C_{ij}) = c$. Let
$D_i = G_i \cap C_{i0} \cap C_{i1}$, $q = \varphi c^2$ and
$K = \sum_{i < \sigma} \mathbf{1}_{D_i}$. Then $P(D_i) = q$ for every $i$, $q \in [0, 1]$, $K$
has law $\operatorname{Bin}(\sigma, q)$ under $P$, and for every $N \in \mathbb{N}$,
$P(K \ge N) = \sum_{k=N}^{\sigma} \binom{\sigma}{k} q^k (1 - q)^{\sigma - k}$. Derived here from
the rare-genotype part of `binomial_discovery_probability`, which gives the law as a mass function.

Source: M. C. Wendl and R. K. Wilson, BMC Genomics 10 (2009), 485, Theorem 2 (Eq. 4, with Eq. 3)
and its proof; the bound $q \in [0, 1]$ is derived here. -/
theorem genotype_detection_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ : ℕ}
    (φ c : unitInterval) (G : Fin σ → Set Ω) (C : Fin σ → Fin 2 → Set Ω)
    (hG : ∀ i, MeasurableSet (G i)) (hC : ∀ i j, MeasurableSet (C i j))
    (hind : iIndepSet (Sum.elim G (Function.uncurry C)) P)
    (hφ : ∀ i, P.real (G i) = φ) (hc : ∀ i j, P.real (C i j) = c) :
    let D := fun i => G i ∩ C i 0 ∩ C i 1
    let q := (φ : ℝ) * (c : ℝ) ^ 2
    let K := fun ω => ∑ i, (D i).indicator (1 : Ω → ℕ) ω
    (∀ i, P.real (D i) = q) ∧ ∃ hq : q ∈ Set.Icc 0 1,
      HasLaw K (binomial σ ⟨q, hq⟩) P ∧ ∀ N, P.real {ω | N ≤ K ω} = binomTail σ N q := by
  intro D q K
  have := hind.isProbabilityMeasure
  obtain ⟨hdet, hmass, htail⟩ := (binomial_discovery_probability P σ φ c).2 G C hG hC hind hφ hc
  obtain ⟨hg, hga, ha⟩ := detection_bounds φ.2 c.2
  refine ⟨hdet, ⟨hg, hga.trans ha⟩, hasLaw_detectionCount D (fun i => ?_) _ hmass htail⟩
  exact ((hG i).inter (hC i 0)).inter (hC i 1)

/-- The binomial discovery tail of Wendl and Wilson (2009, Theorems 1–2) cannot decrease if
per-sample detection probability and sample size increase and the discovery threshold decreases.
Both probability endpoints and all natural sample sizes and thresholds are included. The
monotonicity is derived here; the source gives only the tail (its Eq. 3). -/
theorem discovery_tail_mono {p q : ℝ} {σ₁ σ₂ N₁ N₂ : ℕ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1) (hσ : σ₁ ≤ σ₂) (hN : N₂ ≤ N₁) :
    binomTail σ₁ N₁ p ≤ binomTail σ₂ N₂ q := by
  have hs : Monotone (fun n => binomTail n N₁ q) := by
    apply monotone_nat_of_le_succ
    intro n
    cases N₁ with
    | zero => simp [binomTail_zero]
    | succ k =>
      rw [binomTail_succ_trials]
      have hq₀ := hp.trans hpq
      have hq₁ := sub_nonneg.mpr hq
      exact le_add_of_nonneg_right (by positivity)
  calc
    binomTail σ₁ N₁ p ≤ binomTail σ₁ N₁ q :=
      monotoneOn_binomTail σ₁ N₁ ⟨hp, hpq.trans hq⟩ ⟨hp.trans hpq, hq⟩ hpq
    _ ≤ binomTail σ₂ N₁ q := hs hσ
    _ ≤ binomTail σ₂ N₂ q := antitone_nat_of_succ_le (f := fun k => binomTail σ₂ k q)
      (fun k => binomTail_succ_le σ₂ k (hp.trans hpq) hq) hN

/-- In the two independent-event models of Wendl and Wilson (2009, Theorems 1–2), suppose
allele frequency and genotype frequency are both `φ`, and each chromosome has coverage
probability `c`. A genotype discovery is no more probable than an allele discovery when the
allele study has at least as many samples and requires no more positive samples. The measures
may differ; no independence between studies is assumed. The comparison is derived here; the
source gives only the two discovery probabilities. -/
theorem genotype_discovery_le_allele {Ωg Ωa : Type*} [MeasurableSpace Ωg] [MeasurableSpace Ωa]
    {Pg : Measure Ωg} {Pa : Measure Ωa} {g a Ng Na : ℕ} {φ c : ℝ}
    (hφ : φ ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) (hsize : g ≤ a) (hcut : Na ≤ Ng)
    (G : Fin g → Set Ωg) (Cg : Fin g → Fin 2 → Set Ωg)
    (A Ca : Fin a → Fin 2 → Set Ωa)
    (hG : ∀ i, MeasurableSet (G i)) (hCg : ∀ i j, MeasurableSet (Cg i j))
    (hA : ∀ i j, MeasurableSet (A i j)) (hCa : ∀ i j, MeasurableSet (Ca i j))
    (hg : iIndepSet (Sum.elim G (Function.uncurry Cg)) Pg)
    (ha : iIndepSet (Sum.elim (Function.uncurry A) (Function.uncurry Ca)) Pa)
    (hgφ : ∀ i, Pg.real (G i) = φ) (hgc : ∀ i j, Pg.real (Cg i j) = c)
    (haφ : ∀ i j, Pa.real (A i j) = φ) (hac : ∀ i j, Pa.real (Ca i j) = c) :
    Pg.real {ω | Ng ≤ {i | ω ∈ G i ∩ Cg i 0 ∩ Cg i 1}.ncard} ≤
      Pa.real {ω | Na ≤ {i | ω ∈ (A i 0 ∩ Ca i 0) ∪ (A i 1 ∩ Ca i 1)}.ncard} := by
  have hgeno := (binomial_discovery_probability Pg g φ c).2 G Cg hG hCg hg hgφ hgc
  have hallele := (binomial_discovery_probability Pa a φ c).1 A Ca hA hCa ha haφ hac
  rw [hgeno.2.2 Ng, hallele.2.2 Na]
  obtain ⟨hp, hpq, hq⟩ := detection_bounds hφ hc
  exact discovery_tail_mono hp hpq hq hsize hcut

end Domains.Biology.StatisticalGenetics.RareVariantDiscoveryComparison
