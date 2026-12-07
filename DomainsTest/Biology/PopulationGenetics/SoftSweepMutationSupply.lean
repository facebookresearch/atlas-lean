/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SoftSweepMutationSupply
import MathlibExt.Probability.Distributions.BetaVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for beta-binomial estimation of the beneficial mutation supply

Single-origin probabilities `numAllelesProb θ n 1`: `1` for one sequence, `0` for the empty sample,
`1 / (1 + θ)` for two sequences (from the definition, the product form and the gamma form), and the
source's 30% for a sample of six at `θ = 0.62`. The allele-count law: `1/3` at `θ = 2` and `3/10` at
`θ = 4` for no copy of allele `1` among two sequences, and `1/2` for one copy out of one at `θ = 2`.
The likelihood: the empty product, a two-population value, an impossible count, its beta-function
form and the product-measure reading. A non-maximizer and the positivity requirement of
`IsSupplyMLE`, the source's estimates `0.31` and `1.55 × 10⁵`, the monomorphic no-maximizer theorem,
and origin counts for concrete samples and for `m` sequences from `m` origins.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Ewens (ewensProb numAllelesProb)
open Domains.Biology.PopulationGenetics.SoftSweepMutationSupply

namespace DomainsTest.Biology.PopulationGenetics.SoftSweepMutationSupply

/-! ### Single-origin probabilities -/

/-- One sampled sequence always has a single origin: `numAllelesProb θ 1 1 = 1` for `θ ≠ 0`,
from the definition. -/
example (θ : ℝ) (hθ : θ ≠ 0) : numAllelesProb θ 1 1 = 1 := by
  have h : (univ.filter fun π : Nat.Partition 1 => π.parts.card = 1) = univ :=
    filter_true_of_mem fun π _ => by simp
  rw [numAllelesProb, h, Fintype.sum_unique]
  simp [ewensProb, Nat.Partition.partition_one_parts, hθ]

/-- The empty sample has no origin: `numAllelesProb θ 0 1 = 0`, from the definition. -/
example (θ : ℝ) : numAllelesProb θ 0 1 = 0 := by
  have h : (univ.filter fun π : Nat.Partition 0 => π.parts.card = 1) = ∅ :=
    filter_false_of_mem fun π _ => by simp
  rw [numAllelesProb, h, sum_empty]

/-- Two sampled sequences share their origin with probability `1 / (1 + θ)`, from the
definition: the partition `{2}` is the only partition of `2` with one part. -/
example (θ : ℝ) (hθ : 0 < θ) : numAllelesProb θ 2 1 = 1 / (1 + θ) := by
  have h : (univ.filter fun π : Nat.Partition 2 => π.parts.card = 1) =
      {Nat.Partition.indiscrete 2} := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hc
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
      have hs := π.parts_sum
      rw [ha, Multiset.sum_singleton] at hs
      exact Nat.Partition.ext (by rw [ha, hs]; simp)
    · rintro rfl
      simp
  rw [numAllelesProb, h, sum_singleton]
  have : θ * (θ + 1) ≠ 0 := by positivity
  simp [ewensProb, ascPochhammer_succ_eval]
  field_simp
  ring

/-- The product form for two sequences: `∏_{i ∈ [1, 2)} i / (i + θ) = 1 / (1 + θ)`. -/
example (θ : ℝ) (hθ : 0 < θ) : numAllelesProb θ 2 1 = 1 / (1 + θ) := by
  rw [numAllelesProb_one_eq_prod hθ (by norm_num)]
  simp [add_comm]

/-- The gamma form for two sequences: `Γ(2) Γ(1 + θ) / Γ(2 + θ) = 1 / (1 + θ)`. -/
example (θ : ℝ) (hθ : 0 < θ) : numAllelesProb θ 2 1 = 1 / (1 + θ) := by
  rw [numAllelesProb_one_eq_gamma hθ (by norm_num)]
  have h2 : ((2 : ℕ) : ℝ) + θ = (1 + θ) + 1 := by push_cast; ring
  have hg : 0 < Real.Gamma (1 + θ) := Real.Gamma_pos_of_pos (by linarith)
  rw [h2, Real.Gamma_add_one (by positivity), show ((2 : ℕ) : ℝ) = 1 + 1 by norm_num,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  field_simp

/-- The source's sample of six at the supply `0.31`, that is `θ = 0.62`: the probability of a
single origin is about 30%, between `0.30` and `0.31`. -/
example : 0.30 < numAllelesProb 0.62 6 1 ∧ numAllelesProb 0.62 6 1 < 0.31 := by
  rw [numAllelesProb_one_eq_prod (by norm_num) (by norm_num)]
  simp only [prod_Ico_succ_top, Nat.reduceLeDiff, Ico_self, prod_empty]
  norm_num [Finset.prod_Ico_succ_top]

/-- Two sequences have two origins with probability `θ / (1 + θ)`. -/
example (θ : ℝ) (hθ : 0 < θ) :
    ∑ π : Nat.Partition 2 with 2 ≤ π.parts.card, ewensProb θ π = θ / (1 + θ) := by
  rw [sum_ewensProb_two_le_card hθ (by norm_num), numAllelesProb_one_eq_prod hθ (by norm_num)]
  have : 1 + θ ≠ 0 := by positivity
  simp [add_comm]
  field_simp
  ring

/-! ### The allele-count law and the likelihood -/

/-- At `θ = 2`, that is `Beta(1, 1)`, two sequences carry no copy of allele `1` with probability
`1/3`, from the definition through the beta-binomial evidence. -/
example : alleleCountLaw 2 2 {0} = ENNReal.ofReal (1 / 3) := by
  rw [alleleCountLaw, Cslib.MachineLearning.Bayesian.binomialKernel_comp_betaMeasure
    (by norm_num) (by norm_num), choose_mul_beta_div_beta_eq_betaBinomialPMF (by norm_num)
    (by norm_num)]
  congr 1
  norm_num [betaBinomialPMF, ascPochhammer_succ_eval]

/-- At `θ = 4`, that is `Beta(2, 2)`, two sequences carry no copy of allele `1` with probability
`2 · 3 / (4 · 5) = 3/10`, from the definition. -/
example : alleleCountLaw 4 2 {0} = ENNReal.ofReal (3 / 10) := by
  rw [alleleCountLaw, Cslib.MachineLearning.Bayesian.binomialKernel_comp_betaMeasure
    (by norm_num) (by norm_num), choose_mul_beta_div_beta_eq_betaBinomialPMF (by norm_num)
    (by norm_num)]
  congr 1
  norm_num [betaBinomialPMF, ascPochhammer_succ_eval]

/-- At `θ = 2`, one sequence carries allele `1` with probability `1/2`. -/
example : alleleCountLaw 2 1 {1} = ENNReal.ofReal (1 / 2) := by
  rw [alleleCountLaw_singleton (by norm_num)]
  congr 1
  norm_num [betaBinomialPMF, ascPochhammer_succ_eval]

/-- The allele-count law at `θ = 2` is a probability measure. -/
example : IsProbabilityMeasure (alleleCountLaw 2 3) :=
  isProbabilityMeasure_alleleCountLaw (by norm_num) 3

/-- No population: the likelihood is the empty product `1`. -/
example (θ : ℝ) : supplyLikelihood (ι := Fin 0) ![] ![] θ = 1 := by
  simp [supplyLikelihood]

/-- Two populations at `θ = 2`: one copy of allele `1` out of two (mass `1/3`) and none out of one
(mass `1/2`) give the likelihood `1/6`. -/
example : supplyLikelihood ![2, 1] ![1, 0] 2 = 1 / 6 := by
  norm_num [supplyLikelihood, Fin.prod_univ_two, betaBinomialPMF, ascPochhammer_succ_eval]

/-- Two copies of allele `1` among two sequences at `θ = 2` have mass `1/3`, as no copy does. -/
example : supplyLikelihood ![2] ![2] 2 = 1 / 3 := by
  norm_num [supplyLikelihood, betaBinomialPMF, ascPochhammer_succ_eval]

/-- An impossible count, two copies of allele `1` in a sample of one, has likelihood `0`. -/
example (θ : ℝ) : supplyLikelihood ![1] ![2] θ = 0 := by
  simp [supplyLikelihood, betaBinomialPMF]

/-- The beta-function form of the two-population likelihood at `θ = 2`. -/
example : supplyLikelihood ![2, 1] ![1, 0] 2 =
    ((2 : ℕ).choose 1 : ℝ) * (beta (1 + 1) (1 + 1) / beta 1 1) *
      (((1 : ℕ).choose 0 : ℝ) * (beta (0 + 1) (1 + 1) / beta 1 1)) := by
  rw [supplyLikelihood_eq_beta _ _ (by norm_num), Fin.prod_univ_two]
  norm_num

/-- The likelihood is the probability of the observed counts under independent populations. -/
example :
    Measure.pi (fun i => alleleCountLaw 2 (![2, 1] i)) {![1, 0]} = ENNReal.ofReal (1 / 6) := by
  rw [pi_alleleCountLaw_singleton _ _ (by norm_num)]
  congr 1
  norm_num [supplyLikelihood, Fin.prod_univ_two, betaBinomialPMF, ascPochhammer_succ_eval]

/-! ### Maximum likelihood and the estimates -/

/-- With no population the likelihood is the constant `1`, so `θhat = 1` maximizes it. -/
example : IsSupplyMLE (ι := Fin 0) ![] ![] 1 :=
  ⟨one_pos, fun _ _ => le_rfl⟩

/-- A maximum-likelihood estimate must be positive. -/
example : ¬IsSupplyMLE (ι := Fin 0) ![] ![] 0 := fun h => lt_irrefl _ h.1

/-- One population with two sequences and no copy of allele `1`: `θ = 2` is not a maximizer,
since `θ = 1` has the larger likelihood `3/8 > 1/3`. -/
example : ¬IsSupplyMLE ![2] ![0] 2 := by
  rintro ⟨-, h⟩
  have h1 := h 1 one_pos
  simp only [supplyLikelihood, Fin.prod_univ_one, Matrix.cons_val_zero] at h1
  norm_num [betaBinomialPMF, ascPochhammer_succ_eval] at h1

/-- The same data has no maximum-likelihood estimate at all. -/
example (θhat : ℝ) : ¬IsSupplyMLE ![2] ![0] θhat :=
  not_isSupplyMLE_of_monomorphic (fun i => Or.inl (by fin_cases i; simp)) ⟨0, by simp⟩ θhat

/-- Six sequences of one allele in one population and four of the other allele in another: the
likelihood decreases in `θ`. -/
example : StrictAntiOn (supplyLikelihood ![6, 4] ![6, 0]) (Set.Ioi 0) :=
  supplyLikelihood_strictAntiOn_of_monomorphic
    (fun i => by fin_cases i <;> simp) ⟨0, by simp⟩

/-- The source's estimate `θhat = 0.62` gives the supply `0.31`. -/
example : supplyEstimate 0.62 = 0.31 := by
  norm_num [supplyEstimate]

/-- With `μ = 2 × 10⁻⁶`, `θhat = 0.62` gives the effective size `1.55 × 10⁵`. -/
example : effectiveSizeEstimate (2 / 10 ^ 6) 0.62 = 155000 := by
  norm_num [effectiveSizeEstimate]

/-- The inverse relation at the source's numbers: `θ = 2 · 155000 · (2 × 10⁻⁶) = 0.62`. -/
example : effectiveSizeEstimate (2 / 10 ^ 6) 0.62 = 155000 :=
  (effectiveSizeEstimate_eq_iff (by norm_num)).mpr (by norm_num)

/-- The supply at `N_e = 155000` and `μ = 2 × 10⁻⁶` is `N_e μ = 0.31`. -/
example : supplyEstimate 0.62 = 155000 * (2 / 10 ^ 6) :=
  supplyEstimate_eq_mul (by norm_num)

/-! ### Origins of the sampled sequences -/

/-- Three sequences from one origin. -/
example : numOrigins (fun _ : Fin 3 => (7 : ℕ)) = 1 := by
  decide

/-- Three sequences from three origins. -/
example : numOrigins (id : Fin 3 → Fin 3) = 3 := by
  decide

/-- Three sequences, the first from origin `0` and the others from origin `1`. -/
example : numOrigins (fun i : Fin 3 => if i = 0 then (0 : ℕ) else 1) = 2 := by
  decide

/-- `m` sequences from `m` distinct origins have `m` origins, for every `m`. -/
example (m : ℕ) : numOrigins (id : Fin m → Fin m) = m := by
  simp [numOrigins]

/-- The empty sample has no origin. -/
example : numOrigins (fun i : Fin 0 => (i : ℕ)) = 0 := by
  decide

/-- Origins `0, 1, 1` creating alleles `true` (allele `1`) and `false`: the sample contains both
alleles, so it has at least two origins. -/
example : 2 ≤ numOrigins (fun i : Fin 3 => if i = 0 then (0 : Fin 2) else 1) :=
  two_le_numOrigins_of_polymorphic (fun o : Fin 2 => decide (o = 0)) (by decide) (by decide)

/-- Different alleles at two sequences force two origins. -/
example : 2 ≤ numOrigins (fun i : Fin 2 => i) :=
  two_le_numOrigins_of_allele_ne (fun o : Fin 2 => (o : ℕ)) (s := 0) (t := 1) (by decide)

/-- Two sequences of one allele are compatible with a hard and with a soft sweep. -/
example : (∃ (origin : Fin 2 → Fin 2) (allele : Fin 2 → Bool),
      numOrigins origin = 1 ∧ ∀ s, allele (origin s) = true) ∧
    ∃ (origin : Fin 2 → Fin 2) (allele : Fin 2 → Bool),
      numOrigins origin = 2 ∧ ∀ s, allele (origin s) = true :=
  exists_numOrigins_eq_one_and_two (by simp) true

end DomainsTest.Biology.PopulationGenetics.SoftSweepMutationSupply
