/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.ADMIXTOOLS

@[expose] public section

open MeasureTheory MathlibExt.Biology.PopulationGenetics.ADMIXTOOLS
open MathlibExt.Biology.PopulationGenetics.FStatistics

namespace WantedExt.Biology.FrequencyDMin

/-- For derived-allele frequencies `q i j` at site `i` (coordinates 0, 1, 2 are P1, P2, P3;
coordinate 3, the outgroup, is not used), the ABBA, BABA and BBAA totals ∑ᵢ (1 − qᵢ₀) qᵢ₁ qᵢ₂,
∑ᵢ qᵢ₀ (1 − qᵢ₁) qᵢ₂ and ∑ᵢ qᵢ₀ qᵢ₁ (1 − qᵢ₂); with the outgroup fixed for the ancestral allele
these are the expected site-pattern counts (Malinsky, Matschiner and Svardal, equations 1a–c). -/
def polarizedTotals {n : ℕ} (q : Fin n → Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![∑ i, (1 - q i 0) * q i 1 * q i 2,
    ∑ i, q i 0 * (1 - q i 1) * q i 2,
    ∑ i, q i 0 * q i 1 * (1 - q i 2)]

/-- Unpolarized ABBA and BABA totals, including complementary allele orientations:
∑ᵢ ((1 − qᵢ₀) qᵢ₁ qᵢ₂ (1 − qᵢ₃) + qᵢ₀ (1 − qᵢ₁) (1 − qᵢ₂) qᵢ₃) and
∑ᵢ (qᵢ₀ (1 − qᵢ₁) qᵢ₂ (1 − qᵢ₃) + (1 − qᵢ₀) qᵢ₁ (1 − qᵢ₂) qᵢ₃). -/
def unpolarizedTotals {n : ℕ} (q : Fin n → Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![∑ i, ((1 - q i 0) * q i 1 * q i 2 * (1 - q i 3) +
      q i 0 * (1 - q i 1) * (1 - q i 2) * q i 3),
    ∑ i, (q i 0 * (1 - q i 1) * q i 2 * (1 - q i 3) +
      (1 - q i 0) * q i 1 * (1 - q i 2) * q i 3)]

/-- The three choices of P3, keeping the outgroup in coordinate 3: the reorderings
(0, 1, 2, 3), (0, 2, 1, 3) and (1, 2, 0, 3). -/
def trioOrder : Fin 3 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 2, 1, 3], ![1, 2, 0, 3]]

/-- The pattern-total pair for each choice of P3: (t₀, t₁), (t₀, t₂) and (t₁, t₂). -/
def trioPair (t : Fin 3 → ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![t 0, t 1], ![t 0, t 2], ![t 1, t 2]]

/-- Every denominator used in the trio minimum is positive. -/
def positivePairSums (t : Fin 3 → ℝ) : Prop :=
  0 < t 0 + t 1 ∧ 0 < t 0 + t 2 ∧ 0 < t 1 + t 2

/-- Green/Durand signed D, (u − v)/(u + v), with a positive denominator u + v > 0 required at use
sites. -/
noncomputable def signedD (u v : ℝ) (_h : 0 < u + v) : ℝ :=
  (u - v) / (u + v)

/-- D after ordering the first two populations to make its numerator nonnegative. -/
noncomputable def orderedD (u v : ℝ) (h : 0 < u + v) : ℝ :=
  if v ≤ u then signedD u v h else signedD v u (by simpa [add_comm] using h)

/-- For totals t with positive pairwise sums,
min(|t₀ − t₁|/(t₀ + t₁), |t₀ − t₂|/(t₀ + t₂), |t₁ − t₂|/(t₁ + t₂)). -/
noncomputable def minimumD (t : Fin 3 → ℝ) (_h : positivePairSums t) : ℝ :=
  min (|t 0 - t 1| / (t 0 + t 1))
    (min (|t 0 - t 2| / (t 0 + t 2)) (|t 1 - t 2| / (t 1 + t 2)))

/-- Frequency-based ABBA–BABA counts and the minimum D score of a trio.

Coordinates 0, 1, 2, 3 represent P1, P2, P3, O. Frequencies lie in [0, 1];
polarized counts assume an ancestral outgroup. The counts are real expected counts
under independent draws of one allele per population at each site, as encoded by
`sampleExpect` and its product factorization `sampleExpect_prod`. The BBAA expectation
uses `abbaPol` with coordinates (P3, P1, P2, O). No independence across sites is needed
to add expectations. `integral_eq_sampleExpect` supplies the probabilistic interpretation
for measurable independent Boolean draws with the specified marginals.

The three choices of P3 select the three pairs of totals. Ordering P1 and P2 gives
the absolute signed D, and `minimumD` minimizes normalized differences, not raw
numerators. All three denominators must be positive; no score is assigned when
this fails. The totals (1, 3, 6) illustrate the distinction.

For a fixed true tree arrangement without gene flow, the null clause uses a finite-edge
`DriftModel`, its square-integrability and orthogonality assumptions, explicit disjoint
P1–P2 and P3–O paths, integrable unpolarized expectations, and an ancestral outgroup.
It is the finite-site polarized consequence of
`DriftModel.integral_sampleExpect_abba_eq_baba`. The minimum is pointwise at most
absolute D in that arrangement. The null conclusion is equality of expected counts.
Selection of the arrangement and sign makes the score nonnegative; the page's warning
that this does not give a finite-sample expectation-zero statistic is interpretation,
not an additional expectation claim here. A significantly positive score assessed by
block jackknife is evidence of gene flow without knowing the trio topology; this
statistical interpretation is not an unconditional implication from a positive observed score.

With a polymorphic outgroup, complementary orientations give the unpolarized totals.
Their Green/Durand signed D is the negative of Patterson's four-population D with
numerator ∑ᵢ (pᵢ₁ - pᵢ₂)(pᵢ₃ - pᵢO) and denominator
∑ᵢ (pᵢ₁ + pᵢ₂ - 2pᵢ₁pᵢ₂)(pᵢ₃ + pᵢO - 2pᵢ₃pᵢO).
Swapping P1 and P2 reconciles the signs.

Sources: M. Malinsky, M. Matschiner, H. Svardal, “Dsuite — Fast D-statistics and related
admixture evidence from VCF files”, Molecular Ecology Resources (2020),
doi: 10.1111/1755-0998.13265; M. Malinsky, H. Svardal, A. M. Tyers et al.,
“Whole-genome sequences of Malawi cichlids reveal multiple radiations interconnected
by gene flow”, Nature Ecology & Evolution 2 (2018), 1940–1955,
doi: 10.1038/s41559-018-0717-x. -/
theorem_wanted frequency_counts_minimum_d (n : ℕ) :
    (∀ (q : Fin n → Fin 4 → ℝ)
      (hq : ∀ i j, q i j ∈ Set.Icc (0 : ℝ) 1)
      (hO : ∀ i, q i 3 = 0)
      (hPos : positivePairSums (polarizedTotals q)),
      let t := polarizedTotals q
      t = ![∑ i, sampleExpect abbaPol (q i),
        ∑ i, sampleExpect babaPol (q i),
        ∑ i, sampleExpect abbaPol ![q i 2, q i 0, q i 1, q i 3]] ∧
      (∀ r : Fin 3,
        ![(polarizedTotals (fun i j => q i (trioOrder r j))) 0,
          (polarizedTotals (fun i j => q i (trioOrder r j))) 1] = trioPair t r) ∧
      (∀ r : Fin 3, ∃ hPair : 0 < trioPair t r 0 + trioPair t r 1,
        0 ≤ orderedD (trioPair t r 0) (trioPair t r 1) hPair ∧
        orderedD (trioPair t r 0) (trioPair t r 1) hPair =
          |signedD (trioPair t r 0) (trioPair t r 1) hPair| ∧
        minimumD t hPos ≤ |signedD (trioPair t r 0) (trioPair t r 1) hPair|) ∧
      minimumD t hPos =
        min (|signedD (t 0) (t 1) hPos.1|)
          (min (|signedD (t 0) (t 2) hPos.2.1|)
            (|signedD (t 1) (t 2) hPos.2.2|)) ∧
      0 ≤ minimumD t hPos) ∧
    (∀ (q : Fin n → Fin 4 → ℝ) (hq : ∀ i j, q i j ∈ Set.Icc (0 : ℝ) 1),
      let u := unpolarizedTotals q
      u = ![∑ i, sampleExpect abba (q i), ∑ i, sampleExpect baba (q i)] ∧
      (∀ hO : ∀ i, q i 3 = 0,
        u = ![(polarizedTotals q) 0, (polarizedTotals q) 1]) ∧
      (∀ hPos : 0 < u 0 + u 1,
        signedD (u 0) (u 1) hPos =
          -((∑ i, (q i 0 - q i 1) * (q i 2 - q i 3)) /
            (∑ i, (q i 0 + q i 1 - 2 * q i 0 * q i 1) *
              (q i 2 + q i 3 - 2 * q i 2 * q i 3))))) ∧
    (∀ (Ω E : Type) [m : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] [Fintype E]
      (M : Fin n → DriftModel μ E (Fin 4))
      (hFreq : ∀ i j ω, (M i).freq j ω ∈ Set.Icc (0 : ℝ) 1)
      (hO : ∀ i ω, (M i).freq 3 ω = 0)
      (hDisjoint : ∀ i e,
        ((M i).weight 0 e - (M i).weight 1 e) *
          ((M i).weight 2 e - (M i).weight 3 e) = 0)
      (hAbba : ∀ i, Integrable
        (fun ω => sampleExpect abba (fun j => (M i).freq j ω)) μ)
      (hBaba : ∀ i, Integrable
        (fun ω => sampleExpect baba (fun j => (M i).freq j ω)) μ),
      (∫ ω, (polarizedTotals (fun i j => (M i).freq j ω)) 0 ∂μ) =
        ∫ ω, (polarizedTotals (fun i j => (M i).freq j ω)) 1 ∂μ) ∧
    (∃ hExample : positivePairSums (![1, 3, 6] : Fin 3 → ℝ),
      minimumD ![1, 3, 6] hExample = 3 / 9 ∧
      |(1 : ℝ) - 3| < |(3 : ℝ) - 6| ∧
      |(1 : ℝ) - 3| < |(1 : ℝ) - 6| ∧
      |(1 : ℝ) - 3| / (1 + 3) = 2 / 4 ∧
      (3 : ℝ) / 9 < 2 / 4)

end WantedExt.Biology.FrequencyDMin
