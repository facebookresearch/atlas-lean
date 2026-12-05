/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.Distributions.Binomial
import MathlibExt.Data.Finset.PowersetCardOverlap
import MathlibExt.Probability.Distributions.BinomialExpectation
import MathlibExt.Probability.Statistics.ExactTests.BinomialTest
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimating a subset total under independent vertex sampling

Attach a real weight to each `m`-subset of a finite population. Only subsets contained
in the sample contribute to the observed total. Given the sample size `r ≥ m`, scaling
by `choose n m / choose r m` recovers the population total **in expectation**. Mixing
these layers loses exactly the binomial mass below `m`, because the estimator there is zero.
This random denominator is not the reciprocal of the marginal inclusion probability `p ^ m`.

The identities are finite sums. Outside `0 ≤ p ≤ 1` they are algebraic identities only.
The geometric bias bound uses the binomial generating function at `1/2`.

Reference: N. H. Tran, K. P. Choi and L. Zhang, Nature Communications 4, 2241 (2013),
estimator (1) and Theorem 1, https://doi.org/10.1038/ncomms3241.
-/

@[expose] public section

open Finset ProbabilityTheory Filter
open scoped Topology

namespace MathlibExt.Probability.Sampling.VertexSampling

variable {α : Type*}

/-- Sum of the weights on the `m`-subsets of `S`. No weight outside `S` is inspected. -/
noncomputable def count (m : ℕ) (w : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ T ∈ S.powersetCard m, w T

/-- Expansion factor for a sample of size `r` from `n` vertices, zero if `r < m`. -/
noncomputable def scale (n m r : ℕ) : ℝ :=
  if m ≤ r then (n.choose m : ℝ) / r.choose m else 0

/-- Estimate of the population weight using just its size and the observed sample. -/
noncomputable def estimate (n m : ℕ) (w : Finset α → ℝ) (S : Finset α) : ℝ :=
  scale n m S.card * count m w S

/-- Expectation for independent retention of each element of `U` with probability `p`.
The inner sum runs over individual samples, **not** over equally likely sample sizes:
each specific `r`-subset has product mass `p ^ r * (1 - p) ^ (U.card - r)`. -/
noncomputable def expectation (U : Finset α) (p : ℝ) (X : Finset α → ℝ) : ℝ :=
  ∑ r ∈ range (U.card + 1), p ^ r * (1 - p) ^ (U.card - r) * ∑ S ∈ U.powersetCard r, X S

/-- The layer sum is the expectation on the powerset with the independent product mass
of each particular sample. In particular, grouping by size introduces no extra binomial factor. -/
theorem expectation_eq_sum_powerset (U : Finset α) (p : ℝ) (X : Finset α → ℝ) :
    expectation U p X = ∑ S ∈ U.powerset, p ^ S.card * (1 - p) ^ (U.card - S.card) * X S := by
  have hs (S : Finset α) (hS : S ∈ U.powerset) : S.card ∈ range (U.card + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hS)))
  have hf (r : ℕ) : (U.powerset.filter fun S => S.card = r) = U.powersetCard r := by
    ext S
    simp only [mem_filter, mem_powerset, mem_powersetCard]
  unfold expectation
  conv_rhs => rw [← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun r _ => ?_
  rw [hf, mul_sum]
  exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]

/-- Number of ways an existing `d`-subset extends to an `r`-subset of an `n`-set.
The guard is essential: natural subtraction alone would assign one extension when `r < d`. -/
def extensions (n r d : ℕ) : ℕ :=
  if d ≤ r then (n - d).choose (r - d) else 0

section

variable [DecidableEq α]

/-- Sum of a constant over the samples of fixed size that contain `D`. -/
theorem sum_layer_containing {D U : Finset α} (hDU : D ⊆ U) (r : ℕ) (a : ℝ) :
    (∑ S ∈ U.powersetCard r, if D ⊆ S then a else 0) =
      (extensions U.card r D.card : ℝ) * a := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  suffices ((U.powersetCard r).filter fun S => D ⊆ S).card = extensions U.card r D.card by
    rw [this]
  by_cases h : D.card ≤ r
  · have hf : ((U.powersetCard r).filter fun S => D ⊆ S) =
        ((U.powersetCard r).filter fun S => (S ∩ D).card = D.card) := by
      ext S
      simp only [mem_filter]
      refine and_congr_right fun _ => ⟨fun hs => by rw [inter_eq_right.mpr hs], fun hs => ?_⟩
      exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right hs.ge)
    rw [hf, card_filter_powersetCard_inter_eq_choose hDU h]
    simp [extensions, h]
  · have hf : ((U.powersetCard r).filter fun S => D ⊆ S) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hr, hd⟩ := mem_filter.mp hS
      have hle := card_le_card hd
      rw [(mem_powersetCard.mp hr).2] at hle
      exact h hle
    simp [hf, extensions, h]

/-- On a subpopulation `S ⊆ U`, summing observable weights agrees with testing the
population subsets for inclusion. -/
theorem count_eq_sum_inclusions {S U : Finset α} (hSU : S ⊆ U) (m : ℕ) (w : Finset α → ℝ) :
    count m w S = ∑ D ∈ U.powersetCard m, if D ⊆ S then w D else 0 := by
  have hf : ((U.powersetCard m).filter fun D => D ⊆ S) = S.powersetCard m := by
    ext D
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hSU, h.2⟩, h.1⟩⟩
  rw [count, ← hf, sum_filter]

end

private theorem sum_layer_count (U : Finset α) (m r : ℕ) (w : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard r, count m w S) = (extensions U.card r m : ℝ) * count m w U := by
  classical
  rw [sum_congr rfl (fun S hS => count_eq_sum_inclusions (mem_powersetCard.mp hS).1 m w),
    sum_comm, count, mul_sum]
  apply sum_congr rfl
  intro D hD
  obtain ⟨hDU, hm⟩ := mem_powersetCard.mp hD
  simpa only [hm] using sum_layer_containing hDU r (w D)

/-- Double-count nested pairs `D ⊆ S` of sizes `m` and `r`, first choosing `D`,
then first choosing `S`. This identity also holds when a layer is empty. -/
private theorem flags (U : Finset α) (m r : ℕ) :
    (U.card.choose m : ℝ) * extensions U.card r m = (U.card.choose r : ℝ) * r.choose m := by
  have oneCount (S : Finset α) : count m (fun _ => 1) S = (S.card.choose m : ℝ) := by
    simp [count, card_powersetCard]
  have h := sum_layer_count U m r (fun _ => 1)
  rw [sum_congr rfl (fun S hS => (oneCount S).trans
    (congrArg (fun k : ℕ => (k.choose m : ℝ)) (mem_powersetCard.mp hS).2)),
    sum_const, nsmul_eq_mul, card_powersetCard, oneCount] at h
  simpa only [mul_comm] using h.symm

/-- Fixed-size layer identity before averaging: divide by `choose U.card r` for the
uniform mean when `r ≤ U.card`. Even the deficient layers are accounted for. -/
theorem sum_layer_estimate (U : Finset α) (m r : ℕ) (w : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard r, estimate U.card m w S) =
      if m ≤ r then (U.card.choose r : ℝ) * count m w U else 0 := by
  have ht (S : Finset α) (hS : S ∈ U.powersetCard r) :
      estimate U.card m w S = scale U.card m r * count m w S := by
    rw [estimate, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl ht, ← mul_sum, sum_layer_count, ← mul_assoc]
  by_cases h : m ≤ r
  · simp only [scale, ite_eq_left h]
    congr 1
    have hr : (r.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    field_simp [hr]
    nlinarith only [flags U m r]
  · simp [scale, h]

private theorem upper_filter (n m : ℕ) :
    ((range (n + 1)).filter fun r => m ≤ r) = Icc m n := by
  ext r
  simp only [mem_filter, mem_range, mem_Icc]
  omega

/-- Exact mean of the ratio estimator: the population total times the binomial upper tail.
The formula includes `m = 0`, `m > U.card`, zero totals, and the endpoint designs. -/
theorem expectation_estimate (U : Finset α) (m : ℕ) (p : ℝ) (w : Finset α → ℝ) :
    expectation U p (estimate U.card m w) = count m w U * binomTail U.card m p := by
  unfold expectation
  simp_rw [sum_layer_estimate, mul_ite, mul_zero]
  rw [← sum_filter, upper_filter, binomTail, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- For an admissible retention probability, the survival factor is the probability
of the event `m ≤ r` under Mathlib's binomial measure. -/
theorem expectation_estimate_binomial (U : Finset α) (m : ℕ) (p : unitInterval)
    (w : Finset α → ℝ) : expectation U p (estimate U.card m w) =
      count m w U * (binomial U.card p).real {r : ℕ | m ≤ r} :=
  (expectation_estimate U m p w).trans (congrArg (count m w U * ·)
    (MathlibExt.Probability.Statistics.ExactTests.upperTail_binomial U.card m p).symm)

/-- Normalization of the finite independent-vertex design. -/
theorem expectation_one (U : Finset α) (p : ℝ) : expectation U p (fun _ => 1) = 1 := by
  have h : estimate U.card 0 (fun _ : Finset α => 1) = fun _ => 1 := by
    funext S
    simp [estimate, scale, count]
  simpa [h, count, binomTail_zero] using expectation_estimate U 0 p (fun _ => 1)

private theorem deficit_sum (n m : ℕ) (p : ℝ) :
    1 - binomTail n m p = ∑ r ∈ range (min m (n + 1)),
      (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) := by
  let a := fun r : ℕ => (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)
  have hlo : ((range (n + 1)).filter fun r => ¬m ≤ r) = range (min m (n + 1)) := by
    ext r
    simp only [mem_filter, mem_range, lt_min_iff]
    omega
  have h := sum_filter_add_sum_filter_not (range (n + 1)) (fun r => m ≤ r) a
  have hall : ∑ r ∈ range (n + 1), a r = 1 := by
    have hf : Icc 0 n = range (n + 1) := by ext i; simp
    simpa only [binomTail, hf, a] using binomTail_zero n p
  rw [upper_filter, hlo, hall] at h
  unfold binomTail
  dsimp [a] at h
  linarith only [h]

/-- Exact relative deficit for a positive total. For `0 ≤ p ≤ 1`, the sum is the
probability of sampling too few vertices, hence the bias is downward. Outside this
interval only the algebraic identity is asserted. The cap is immaterial when `m ≤ U.card + 1`. -/
theorem relative_deficit (U : Finset α) (m : ℕ) (p : ℝ) (w : Finset α → ℝ)
    (hN : 0 < count m w U) :
    1 - expectation U p (estimate U.card m w) / count m w U =
      ∑ r ∈ range (min m (U.card + 1)),
        (U.card.choose r : ℝ) * p ^ r * (1 - p) ^ (U.card - r) := by
  rw [expectation_estimate, mul_div_cancel_left₀ _ hN.ne', deficit_sum]

private theorem deficit_bounds (n m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ 1 - binomTail n m p ∧ 1 - binomTail n m p ≤ (2 : ℝ) ^ m * (1 - p / 2) ^ n := by
  let a := fun r : ℕ => (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)
  have ha (r : ℕ) : 0 ≤ a r :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.2 hp') _)
  simp only [deficit_sum]
  change 0 ≤ (∑ r ∈ range (min m (n + 1)), a r) ∧
    (∑ r ∈ range (min m (n + 1)), a r) ≤ (2 : ℝ) ^ m * (1 - p / 2) ^ n
  refine ⟨sum_nonneg (fun r _ => ha r), ?_⟩
  calc ∑ r ∈ range (min m (n + 1)), a r
      ≤ ∑ r ∈ range (min m (n + 1)), (2 : ℝ) ^ m * (a r * (1 / 2 : ℝ) ^ r) := by
        apply sum_le_sum
        intro r hr
        have hrm : r ≤ m := by have := mem_range.mp hr; omega
        have hpow : (2 : ℝ) ^ r ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hrm
        have hdiv : (1 : ℝ) ≤ 2 ^ m / (2 : ℝ) ^ r :=
          (le_div_iff₀ (by positivity)).mpr (by simpa using hpow)
        have hone : 1 ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ r := by
          simpa only [one_div, inv_pow, ← div_eq_mul_inv] using hdiv
        nlinarith only [mul_le_mul_of_nonneg_left hone (ha r)]
    _ ≤ ∑ r ∈ range (n + 1), (2 : ℝ) ^ m * (a r * (1 / 2 : ℝ) ^ r) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.min_le_right _ _))
        (fun r _ _ => mul_nonneg (by positivity) (mul_nonneg (ha r) (by positivity)))
    _ = (2 : ℝ) ^ m * (1 - p / 2) ^ n := by
      rw [← mul_sum, show (1 - p / 2 : ℝ) = 1 - p + p * (1 / 2) by ring]
      exact congrArg ((2 : ℝ) ^ m * ·) (sum_binomial_mul_pow n p (1 / 2))

/-- A uniform finite-size bound for the downward relative bias. For fixed `m` and
`0 < p ≤ 1`, the base `1 - p/2` is less than one. No bound on the individual weights is needed. -/
theorem relative_deficit_bounds (U : Finset α) (m : ℕ) (w : Finset α → ℝ) (hN : 0 < count m w U)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    let b := 1 - expectation U p (estimate U.card m w) / count m w U
    0 ≤ b ∧ b ≤ (2 : ℝ) ^ m * (1 - p / 2) ^ U.card := by
  dsimp only
  rw [expectation_estimate, mul_div_cancel_left₀ _ hN.ne']
  exact deficit_bounds _ _ hp.le hp'

/-- With fixed subset size and retention probability, the expected fraction tends to one
along any sequence of growing populations whose totals are eventually positive. -/
theorem tendsto_expected_fraction (U : ℕ → Finset α) (m : ℕ) (w : ℕ → Finset α → ℝ)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hg : Tendsto (fun n => (U n).card) atTop atTop)
    (hN : ∀ᶠ n in atTop, 0 < count m (w n) (U n)) :
    Tendsto (fun n => expectation (U n) p (estimate (U n).card m (w n)) / count m (w n) (U n))
      atTop (𝓝 1) := by
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - p / 2)
    (by linarith : 1 - p / 2 < 1)
  have hz : Tendsto (fun n : ℕ => 1 - binomTail n m p) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (deficit_bounds n m hp.le hp').1)
      (fun n => (deficit_bounds n m hp.le hp').2)
    simpa using hgeom.const_mul ((2 : ℝ) ^ m)
  have ht : Tendsto (fun n : ℕ => 1 - (1 - binomTail (U n).card m p)) atTop (𝓝 (1 - 0 : ℝ)) :=
    tendsto_const_nhds.sub (hz.comp hg)
  simp only [sub_sub_cancel, sub_zero] at ht
  apply ht.congr'
  filter_upwards [hN] with n hn
  rw [expectation_estimate, mul_div_cancel_left₀ _ hn.ne']

end MathlibExt.Probability.Sampling.VertexSampling
