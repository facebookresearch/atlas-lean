/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Transcriptomics.ConsistentGroupIsoformProportions

/-!
# Tests for the consistent-group hierarchical model of isoform proportions

Examples at concrete parameters for every definition of
`Domains/Biology/Transcriptomics/ConsistentGroupIsoformProportions.lean`, proved from the
definitions and from Mathlib, MathlibExt and CSLibExt lemmas, without the theorems of that
module:

* `proportions` on two samples, `numConsistent`, `numInconsistent` and `consistencyPrior` on three
  samples; `marginalLik` at `λ = (2, 3)`.
* A gene `P` with two samples of `2` and `1` reads, two isoforms and read probabilities
  `10 d + 3 i + j + 11`, with the origins `Z` (read `0` of sample `0` from isoform `0`, the other
  reads from isoform `1`) and `Z₁` (every read from isoform `1`): `readLik`, `completeLik`,
  `pooledCounts`, `collapsedLik`, `collapsedJoint`, `consistentOdds`, `consistentConditional`,
  `updateOrigin`, `originConditional`, `consistentDraw` and `msiqEstimator` at `λ = (2, 3)` and
  `γ = 2/7`.
* `paramPrior`, `jointWeight`, `evidence`, `latentPosterior` and `posteriorMean` at `a = 5`,
  `b = 7` and `λ = (2, 3)`, or `λ = (2)` for one isoform, through Dirichlet and Beta moments: a
  gene with no reads, two consistent samples with one read each, one sample outside the group
  with one read, and one isoform with one read.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bayesian
open Domains.Biology.Transcriptomics.ConsistentGroupIsoformProportions
open scoped ENNReal Nat

namespace DomainsTest.Biology.Transcriptomics.ConsistentGroupIsoformProportions

private theorem gamma_eq (x : ℝ) (k : ℕ) (h : x = (k : ℝ) + 1) : Real.Gamma x = (k ! : ℝ) := by
  rw [h, Real.Gamma_nat_eq_factorial]

private theorem gamma_2 : Real.Gamma 2 = 1 := by
  rw [gamma_eq 2 1 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_3 : Real.Gamma 3 = 2 := by
  rw [gamma_eq 3 2 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_4 : Real.Gamma 4 = 6 := by
  rw [gamma_eq 4 3 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_5 : Real.Gamma 5 = 24 := by
  rw [gamma_eq 5 4 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_6 : Real.Gamma 6 = 120 := by
  rw [gamma_eq 6 5 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_7 : Real.Gamma 7 = 720 := by
  rw [gamma_eq 7 6 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_8 : Real.Gamma 8 = 5040 := by
  rw [gamma_eq 8 7 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_9 : Real.Gamma 9 = 40320 := by
  rw [gamma_eq 9 8 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_10 : Real.Gamma 10 = 362880 := by
  rw [gamma_eq 10 9 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_11 : Real.Gamma 11 = 3628800 := by
  rw [gamma_eq 11 10 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_12 : Real.Gamma 12 = 39916800 := by
  rw [gamma_eq 12 11 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_13 : Real.Gamma 13 = 479001600 := by
  rw [gamma_eq 13 12 (by norm_num)]
  norm_num [Nat.factorial]

private theorem gamma_14 : Real.Gamma 14 = 6227020800 := by
  rw [gamma_eq 14 13 (by norm_num)]
  norm_num [Nat.factorial]

/-! ### A two-sample gene -/

/-- Two samples with `2` and `1` reads, two isoforms, and read probabilities
`10 d + 3 i + j + 11`. -/
noncomputable def P : ReadData (Fin 2) 1 where
  reads := ![2, 1]
  lik d i j := 10 * (d : ℝ) + 3 * (i : ℝ) + (j : ℝ) + 11

private theorem P_lik (d : Fin 2) (i : Fin (P.reads d)) (j : Fin 2) :
    P.lik d i j = 10 * (d : ℝ) + 3 * (i : ℝ) + (j : ℝ) + 11 := rfl

private theorem prod_reads_zero {M : Type*} [CommMonoid M] (f : Fin (P.reads 0) → M) :
    ∏ i, f i = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ :=
  Fin.prod_univ_two f

private theorem prod_reads_one {M : Type*} [CommMonoid M] (f : Fin (P.reads 1) → M) :
    ∏ i, f i = f ⟨0, by decide⟩ :=
  Fin.prod_univ_one f

/-- Origins: read `0` of sample `0` from isoform `0`, the other two reads from isoform `1`. -/
def Z : P.Origins := fun d i ↦ if (d : ℕ) = 0 ∧ (i : ℕ) = 0 then 0 else 1

private theorem counts_Z : counts (Z 0) 0 = 1 ∧ counts (Z 0) 1 = 1 ∧ counts (Z 1) 0 = 0 ∧
    counts (Z 1) 1 = 1 := by
  decide

example : P.readLik Z = 11 * 15 * 22 := by
  simp only [ReadData.readLik, Fin.prod_univ_two, prod_reads_zero, prod_reads_one]
  norm_num [P_lik, Z]


/-! ### Proportions and the consistency prior -/

/-- A consistent sample takes the shared proportions `α`. -/
example : proportions ![true, false] ![7, 9] (fun d j ↦ 10 * (d : ℝ) + (j : ℝ) + 5) 0 1 = 9 := by
  simp [proportions]

/-- A sample outside the group takes its own proportions `β d`. -/
example : proportions ![true, false] ![7, 9] (fun d j ↦ 10 * (d : ℝ) + (j : ℝ) + 5) 1 0 = 15 := by
  norm_num [proportions]

example : numConsistent ![true, false, true] = 2 := by decide

example : numInconsistent ![true, false, true] = 1 := by decide

/-- `P(E | γ) = γ (1 - γ) γ` for `E = (1, 0, 1)` and `γ = 2/7`. -/
example : consistencyPrior ![true, false, true] (2 / 7) = 2 / 7 * (5 / 7) * (2 / 7) := by
  norm_num [consistencyPrior, Fin.prod_univ_three]

/-! ### Dirichlet–multinomial marginal likelihoods for `λ = (2, 3)` -/

private theorem marginalLik_one_one : marginalLik ![2, 3] ![1, 1] = 1 / 5 := by
  norm_num [marginalLik, multiBeta, Fin.sum_univ_succ, Fin.prod_univ_succ, gamma_2, gamma_3,
      gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9, gamma_10, gamma_11, gamma_12, gamma_13,
      gamma_14]

private theorem marginalLik_zero_one : marginalLik ![2, 3] ![0, 1] = 3 / 5 := by
  norm_num [marginalLik, multiBeta, Fin.sum_univ_succ, Fin.prod_univ_succ, gamma_2, gamma_3,
      gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9, gamma_10, gamma_11, gamma_12, gamma_13,
      gamma_14]

private theorem marginalLik_one_two : marginalLik ![2, 3] ![1, 2] = 4 / 35 := by
  norm_num [marginalLik, multiBeta, Fin.sum_univ_succ, Fin.prod_univ_succ, gamma_2, gamma_3,
      gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9, gamma_10, gamma_11, gamma_12, gamma_13,
      gamma_14]

private theorem marginalLik_zero_two : marginalLik ![2, 3] ![0, 2] = 2 / 5 := by
  norm_num [marginalLik, multiBeta, Fin.sum_univ_succ, Fin.prod_univ_succ, gamma_2, gamma_3,
      gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9, gamma_10, gamma_11, gamma_12, gamma_13,
      gamma_14]

/-- `B(λ + k) / B(λ)` at `λ = (2, 3)` and `k = (0, 1)` is `3/5`. -/
example : marginalLik ![2, 3] ![0, 1] = 3 / 5 := marginalLik_zero_one

/-- At `k = (1, 2)` the marginal likelihood is `2/5 · 3/6 · 4/7 = 4/35`. -/
example : marginalLik ![2, 3] ![1, 2] = 4 / 35 := marginalLik_one_two


/-! ### Likelihoods of the two-sample gene -/

/-- `τ d j = d + 2 j + 3`. -/
example : P.completeLik (fun d j ↦ (d : ℝ) + 2 * (j : ℝ) + 3) Z = 11 * 3 * (15 * 5) * (22 * 6) := by
  simp only [ReadData.completeLik, Fin.prod_univ_two, prod_reads_zero, prod_reads_one]
  norm_num [P_lik, Z]

example : P.pooledCounts Z ![true, false] 0 = 1 ∧ P.pooledCounts Z ![true, false] 1 = 1 := by
  simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]

example : P.pooledCounts Z ![false, true] 0 = 0 ∧ P.pooledCounts Z ![true, true] 1 = 2 := by
  simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]

private theorem readLik_Z : P.readLik Z = 11 * 15 * 22 := by
  simp only [ReadData.readLik, Fin.prod_univ_two, prod_reads_zero, prod_reads_one]
  norm_num [P_lik, Z]

private theorem collapsedLik_Z :
    P.collapsedLik ![2, 3] Z ![true, false] = 11 * 15 * 22 * (1 / 5) * (3 / 5) := by
  have h0 : (fun j ↦ P.pooledCounts Z ![true, false] j) = ![1, 1] := by
    funext j
    fin_cases j <;> simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]
  have h1 : counts (Z 1) = ![0, 1] := by
    funext j
    fin_cases j <;> simp [counts_Z]
  rw [ReadData.collapsedLik, readLik_Z, show P.pooledCounts Z ![true, false] = ![1, 1] from h0,
    marginalLik_one_one, Fin.prod_univ_two]
  simp [h1, marginalLik_zero_one]

/-- The collapsed likelihood of `Z` with `E = (1, 0)` is `readLik Z` times
`B(λ + (1, 1)) / B(λ)` times `B(λ + (0, 1)) / B(λ)`. -/
example : P.collapsedLik ![2, 3] Z ![true, false] = 2178 / 5 := by
  rw [collapsedLik_Z]
  norm_num

/-- With `γ = 2/7` the collapsed joint gains the factor `γ (1 - γ)`. -/
example : P.collapsedJoint ![2, 3] Z ![true, false] (2 / 7) = 2178 / 5 * (2 / 7 * (5 / 7)) := by
  rw [ReadData.collapsedJoint, collapsedLik_Z]
  norm_num [consistencyPrior, Fin.prod_univ_two]


private theorem update_true : Function.update ![true, false] (1 : Fin 2) true = ![true, true] := by
  decide

private theorem update_false :
    Function.update ![true, false] (1 : Fin 2) false = ![true, false] := by
  decide

private theorem pool_TF : P.pooledCounts Z ![true, false] = ![1, 1] := by
  funext j
  fin_cases j <;> simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]

private theorem pool_TT : P.pooledCounts Z ![true, true] = ![1, 2] := by
  funext j
  fin_cases j <;> simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]

private theorem counts_Z_one : counts (Z 1) = ![0, 1] := by
  funext j
  fin_cases j <;> simp [counts_Z]

/-- The odds of putting sample `1` into the group with sample `0`, at `γ = 2/7`:
`(2/7)/(5/7) · (4/35) / ((1/5) (3/5)) = 8/21`. -/
example : P.consistentOdds ![2, 3] Z ![true, false] 1 (2 / 7) = 8 / 21 := by
  rw [ReadData.consistentOdds, update_true, update_false, pool_TT, pool_TF, counts_Z_one,
    marginalLik_one_two, marginalLik_one_one, marginalLik_zero_one]
  norm_num

/-- The full conditional probability that sample `1` is consistent is `8/29 = (8/21)/(1 + 8/21)`,
computed from the two collapsed joint probabilities. -/
example : P.consistentConditional ![2, 3] Z ![true, false] 1 (2 / 7) = 8 / 29 := by
  rw [ReadData.consistentConditional, update_true, update_false, ReadData.collapsedJoint,
    ReadData.collapsedJoint, collapsedLik_Z, ReadData.collapsedLik, readLik_Z, pool_TT,
    marginalLik_one_two]
  norm_num [consistencyPrior, Fin.prod_univ_two]

/-! ### Reassigning the first read -/

/-- `Z` with read `0` of sample `0` moved to isoform `1`. -/
noncomputable def Z₁ : P.Origins := P.updateOrigin Z 0 ⟨0, by decide⟩ 1

example : Z₁ 0 ⟨0, by decide⟩ = 1 ∧ Z₁ 0 ⟨1, by decide⟩ = 1 ∧ Z₁ 1 ⟨0, by decide⟩ = 1 := by
  decide

/-- Reassigning read `1` of sample `0` leaves read `0` and sample `1` alone. -/
example : P.updateOrigin Z 0 ⟨1, by decide⟩ 0 0 ⟨0, by decide⟩ = 0 ∧
    P.updateOrigin Z 0 ⟨1, by decide⟩ 0 0 ⟨1, by decide⟩ = 0 ∧
    P.updateOrigin Z 0 ⟨1, by decide⟩ 0 1 ⟨0, by decide⟩ = 1 := by
  decide

private theorem update_zero : P.updateOrigin Z 0 ⟨0, by decide⟩ 0 = Z := by
  decide

private theorem collapsedLik_Z₁ :
    P.collapsedLik ![2, 3] Z₁ ![true, false] = 12 * 15 * 22 * (2 / 5) * (3 / 5) := by
  have hc : counts (Z₁ 0) 0 = 0 ∧ counts (Z₁ 0) 1 = 2 ∧ counts (Z₁ 1) 0 = 0 ∧
      counts (Z₁ 1) 1 = 1 := by
    decide
  have hp : P.pooledCounts Z₁ ![true, false] = ![0, 2] := by
    funext j
    fin_cases j <;> simp [ReadData.pooledCounts, Fin.sum_univ_two, hc]
  have h1 : counts (Z₁ 1) = ![0, 1] := by
    funext j
    fin_cases j <;> simp [hc]
  have hv : Z₁ 0 ⟨0, by decide⟩ = 1 ∧ Z₁ 0 ⟨1, by decide⟩ = 1 ∧ Z₁ 1 ⟨0, by decide⟩ = 1 := by
    decide
  rw [ReadData.collapsedLik, hp, marginalLik_zero_two, Fin.prod_univ_two]
  simp only [ReadData.readLik, Fin.prod_univ_two, prod_reads_zero, prod_reads_one, hv.1, hv.2.1,
    hv.2.2]
  norm_num [h1, marginalLik_zero_one, P_lik]

/-- The full conditional of the origin of read `0` of sample `0`: isoform `0` has probability
`10890 / (10890 + 23760) = 11/35`. -/
example : P.originConditional ![2, 3] Z ![true, false] (2 / 7) 0 ⟨0, by decide⟩ 0 = 11 / 35 := by
  rw [ReadData.originConditional, Fin.sum_univ_two, update_zero,
    show P.updateOrigin Z 0 ⟨0, by decide⟩ 1 = Z₁ from rfl, ReadData.collapsedJoint,
    ReadData.collapsedJoint, collapsedLik_Z, collapsedLik_Z₁]
  norm_num [consistencyPrior, Fin.prod_univ_two]

/-- Isoform `1` has the complementary probability `23760 / 34650 = 24/35`. -/
example : P.originConditional ![2, 3] Z ![true, false] (2 / 7) 0 ⟨0, by decide⟩ 1 = 24 / 35 := by
  rw [ReadData.originConditional, Fin.sum_univ_two, update_zero,
    show P.updateOrigin Z 0 ⟨0, by decide⟩ 1 = Z₁ from rfl, ReadData.collapsedJoint,
    ReadData.collapsedJoint, collapsedLik_Z, collapsedLik_Z₁]
  norm_num [consistencyPrior, Fin.prod_univ_two]

/-! ### Gibbs draws and the MSIQ estimator -/

private theorem P_reads : P.reads = ![2, 1] := rfl

/-- `α_0 = (λ_0 + 1) / (λ_0 + λ_1 + n_0) = 3/7` when only sample `0` is consistent. -/
example : P.consistentDraw ![2, 3] Z ![true, false] 0 = 3 / 7 := by
  rw [ReadData.consistentDraw, pool_TF]
  norm_num [Fin.sum_univ_succ, P_reads]

/-- `α_1 = (λ_1 + 1) / (λ_0 + λ_1 + n_1) = 2/3` when only sample `1` is consistent. -/
example : P.consistentDraw ![2, 3] Z ![false, true] 1 = 2 / 3 := by
  have hp : P.pooledCounts Z ![false, true] 1 = 1 := by
    simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]
  rw [ReadData.consistentDraw, hp]
  norm_num [Fin.sum_univ_succ, P_reads]

/-- Draws `(Z, (1, 0))` at `t = 1`, `(Z₁, (1, 1))` at `t = 2` and `(Z, (0, 1))` otherwise. -/
noncomputable def X (t : ℕ) : P.Origins × (Fin 2 → Bool) :=
  if t = 1 then (Z, ![true, false]) else if t = 2 then (Z₁, ![true, true]) else (Z, ![false, true])

/-- The MSIQ estimator after `T = 2` draws averages `α_1 = 4/7` (from `(Z, (1, 0))`) and
`α_1 = (3 + 3)/(5 + 3) = 3/4` (from `(Z₁, (1, 1))`), ignoring the draw at `t = 0`. -/
example : P.msiqEstimator ![2, 3] X 2 1 = 37 / 56 := by
  have hI : Icc 1 2 = {1, 2} := by decide
  have hp1 : P.pooledCounts Z ![true, false] 1 = 1 := by
    simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]
  have hc : counts (Z₁ 0) 1 = 2 ∧ counts (Z₁ 1) 1 = 1 := by
    decide
  have hp2 : P.pooledCounts Z₁ ![true, true] 1 = 3 := by
    simp [ReadData.pooledCounts, Fin.sum_univ_two, hc]
  rw [ReadData.msiqEstimator, hI, Finset.sum_pair (by norm_num)]
  simp only [X, ↓reduceIte, OfNat.ofNat_ne_one, ReadData.consistentDraw, hp1, hp2]
  norm_num [Fin.sum_univ_succ, P_reads]

/-- After `T = 3` draws the estimator averages `4/7`, `3/4` and `α_1 = 2/3` (from `(Z, (0, 1))` at
`t = 3`). -/
example : P.msiqEstimator ![2, 3] X 3 1 = 167 / 252 := by
  have hI : Icc 1 3 = {1, 2, 3} := by decide
  have hp1 : P.pooledCounts Z ![true, false] 1 = 1 := by
    simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]
  have hc : counts (Z₁ 0) 1 = 2 ∧ counts (Z₁ 1) 1 = 1 := by
    decide
  have hp2 : P.pooledCounts Z₁ ![true, true] 1 = 3 := by
    simp [ReadData.pooledCounts, Fin.sum_univ_two, hc]
  have hp3 : P.pooledCounts Z ![false, true] 1 = 1 := by
    simp [ReadData.pooledCounts, Fin.sum_univ_two, counts_Z]
  rw [ReadData.msiqEstimator, hI, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)]
  simp only [X, ↓reduceIte, OfNat.ofNat_ne_one, ReadData.consistentDraw, hp1, hp2, hp3,
    show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
  norm_num [Fin.sum_univ_succ, P_reads]

/-! ### Integrals against the parameter prior -/

private theorem lintegral_paramPrior_split {D : Type*} [Fintype D] {n : ℕ}
    {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} {g : (D → Fin (n + 1) → ℝ) → ℝ≥0∞} {h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ θ, f θ.1.1 * g θ.1.2 * h θ.2 ∂paramPrior lam a b =
      (∫⁻ α, f α ∂dirichletMeasure lam) *
        (∫⁻ β, g β ∂Measure.pi fun _ : D ↦ dirichletMeasure lam) *
        ∫⁻ γ, h γ ∂betaMeasure a b := by
  have : IsProbabilityMeasure (dirichletMeasure lam) := isProbabilityMeasure_dirichletMeasure hlam
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hfg : Measurable fun x : (Fin (n + 1) → ℝ) × (D → Fin (n + 1) → ℝ) ↦ f x.1 * g x.2 :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have h1 := lintegral_prod_mul (μ := (dirichletMeasure lam).prod
    (Measure.pi fun _ : D ↦ dirichletMeasure lam)) (ν := betaMeasure a b) hfg.aemeasurable
    hh.aemeasurable
  rw [paramPrior, h1, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

private theorem lintegral_betaMeasure_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ) :
    ∫⁻ γ, ENNReal.ofReal (γ ^ k * (1 - γ) ^ m) ∂betaMeasure a b =
      ENNReal.ofReal (beta (a + k) (b + m) / beta a b) := by
  have hm : ∀ a b : ℝ, Measurable (betaPDF a b) := fun a b ↦
    (measurable_betaPDFReal a b).ennreal_ofReal
  rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul _ (hm a b) (by fun_prop)]
  have hpt : ∀ γ, (betaPDF a b * fun γ ↦ ENNReal.ofReal (γ ^ k * (1 - γ) ^ m)) γ =
      ENNReal.ofReal (beta (a + k) (b + m) / beta a b) * betaPDF (a + k) (b + m) γ := fun γ ↦ by
    rw [Pi.mul_apply, betaPDF, betaPDF, ← ENNReal.ofReal_mul (betaPDFReal_nonneg ha hb γ),
      ← ENNReal.ofReal_mul (div_nonneg (beta_pos (by positivity) (by positivity)).le
        (beta_pos ha hb).le), betaPDFReal_mul_pow ha hb]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (hm _ _), lintegral_betaPDF_eq_one (by positivity) (by positivity),
    mul_one]

private theorem lintegral_dirichletMeasure_pow {lam : Fin 2 → ℝ} (hlam : ∀ j, 0 < lam j)
    (k : Fin 2 → ℕ) :
    ∫⁻ θ, ∏ j, ENNReal.ofReal (θ j) ^ k j ∂dirichletMeasure lam =
      ENNReal.ofReal (multiBeta (fun j ↦ lam j + k j) / multiBeta lam) := by
  have : IsProbabilityMeasure (dirichletMeasure fun j ↦ lam j + k j) :=
    isProbabilityMeasure_dirichletMeasure fun j ↦ by have := hlam j; positivity
  have h := congrArg (fun μ : Measure (Fin 2 → ℝ) ↦ μ Set.univ)
    (withDensity_prod_pow_dirichletMeasure hlam k)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
    measure_univ, smul_eq_mul, mul_one] at h
  exact h

private theorem lam_pos : ∀ j, 0 < (![2, 3] : Fin 2 → ℝ) j := by
  intro j
  fin_cases j <;> norm_num

/-! #### A gene without reads -/

/-- One sample, two isoforms, no reads. -/
noncomputable def P₀ : ReadData Unit 1 where
  reads _ := 0
  lik _ i _ := i.elim0

/-- The only assignment of origins when there are no reads. -/
def Z₀ : P₀.Origins := fun _ i ↦ i.elim0

private theorem origins_eq (s : P₀.Origins) : s = Z₀ := by
  funext d i
  exact i.elim0

private theorem prod_P₀ {M : Type*} [CommMonoid M] (f : Fin (P₀.reads ()) → M) : ∏ i, f i = 1 :=
  Fin.prod_univ_zero f

private theorem jointWeight_P₀ (E : Unit → Bool)
    (θ : ((Fin 2 → ℝ) × (Unit → Fin 2 → ℝ)) × ℝ) :
    P₀.jointWeight Z₀ E θ = 1 * 1 * ENNReal.ofReal
      (θ.2 ^ (if E () then 1 else 0) * (1 - θ.2) ^ (if E () then 0 else 1)) := by
  have hr : P₀.readLik Z₀ = 1 := by
    rw [ReadData.readLik, Fintype.prod_unique]
    exact prod_P₀ _
  have hs : ∀ τ : Fin 2 → ℝ, seqLikelihood τ (Z₀ ()) = 1 := fun τ ↦ prod_P₀ _
  rw [ReadData.jointWeight, hr, Fintype.prod_unique, hs, consistencyPrior, Fintype.prod_unique]
  cases E () <;> simp

private theorem evidence_P₀ (E : Unit → Bool) :
    P₀.evidence ![2, 3] 5 7 Z₀ E =
      ENNReal.ofReal (beta (5 + (if E () then 1 else 0 : ℕ)) (7 + (if E () then 0 else 1 : ℕ)) /
        beta 5 7) := by
  rw [ReadData.evidence]
  simp_rw [jointWeight_P₀]
  rw [lintegral_paramPrior_split (f := fun _ ↦ 1) (g := fun _ ↦ 1)
    (h := fun γ ↦ ENNReal.ofReal (γ ^ (if E () then 1 else 0) * (1 - γ) ^ (if E () then 0 else 1)))
    lam_pos (by norm_num) (by norm_num) measurable_const measurable_const (by fun_prop),
    lintegral_betaMeasure_pow (by norm_num) (by norm_num)]
  have : IsProbabilityMeasure (dirichletMeasure (![2, 3] : Fin 2 → ℝ)) :=
    isProbabilityMeasure_dirichletMeasure lam_pos
  simp

private theorem beta_six_seven : beta 6 7 / beta 5 7 = 5 / 12 := by
  norm_num [beta, gamma_2, gamma_3, gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9, gamma_10,
      gamma_11, gamma_12, gamma_13, gamma_14]

private theorem beta_five_eight : beta 5 8 / beta 5 7 = 7 / 12 := by
  norm_num [beta, gamma_2, gamma_3, gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9, gamma_10,
      gamma_11, gamma_12, gamma_13, gamma_14]

/-- With no reads the evidence of `E = 1` is the prior probability `a / (a + b) = 5/12`. -/
example : P₀.evidence ![2, 3] 5 7 Z₀ (fun _ ↦ true) = ENNReal.ofReal (5 / 12) := by
  rw [evidence_P₀]
  norm_num [beta_six_seven]

private theorem evidence_sum :
    ∑ s : P₀.Origins × (Unit → Bool), P₀.evidence ![2, 3] 5 7 s.1 s.2 = 1 := by
  have hE : (univ : Finset (Unit → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by decide
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single Z₀ fun s hs ↦ absurd (origins_eq s) hs, hE,
    Finset.sum_pair (by decide), evidence_P₀, evidence_P₀]
  norm_num [beta_six_seven, beta_five_eight]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- With no reads the posterior of `E = 1` is its prior probability `5/12`. -/
example : P₀.latentPosterior ![2, 3] 5 7 Z₀ (fun _ ↦ true) = ENNReal.ofReal (5 / 12) := by
  rw [ReadData.latentPosterior, evidence_sum, div_one, evidence_P₀]
  norm_num [beta_six_seven]

/-- With no reads the posterior of `E = 0` is its prior probability `b / (a + b) = 7/12`. -/
example : P₀.latentPosterior ![2, 3] 5 7 Z₀ (fun _ ↦ false) = ENNReal.ofReal (7 / 12) := by
  rw [ReadData.latentPosterior, evidence_sum, div_one, evidence_P₀]
  norm_num [beta_five_eight]

/-- With no reads the posterior mean of `α_1` is its prior mean `λ_1 / (λ_0 + λ_1) = 3/5`. -/
example : P₀.posteriorMean ![2, 3] 5 7 1 = ENNReal.ofReal (3 / 5) := by
  have hE : (univ : Finset (Unit → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by decide
  have hnum : ∀ E : Unit → Bool, ∫⁻ θ, ENNReal.ofReal (θ.1.1 1) * P₀.jointWeight Z₀ E θ
      ∂paramPrior ![2, 3] 5 7 = ENNReal.ofReal (3 / 5) *
        ENNReal.ofReal (beta (5 + (if E () then 1 else 0 : ℕ))
          (7 + (if E () then 0 else 1 : ℕ)) / beta 5 7) := fun E ↦ by
    simp_rw [jointWeight_P₀, ← mul_assoc]
    rw [lintegral_paramPrior_split (f := fun α ↦ ENNReal.ofReal (α 1) * 1) (g := fun _ ↦ 1)
      (h := fun γ ↦ ENNReal.ofReal (γ ^ (if E () then 1 else 0) *
        (1 - γ) ^ (if E () then 0 else 1))) lam_pos (by norm_num) (by norm_num)
      ((ENNReal.measurable_ofReal.comp (measurable_pi_apply 1)).mul measurable_const)
      measurable_const (by fun_prop), lintegral_betaMeasure_pow (by norm_num) (by norm_num)]
    have : IsProbabilityMeasure (dirichletMeasure (![2, 3] : Fin 2 → ℝ)) :=
      isProbabilityMeasure_dirichletMeasure lam_pos
    simp only [mul_one, lintegral_const, measure_univ]
    rw [lintegral_dirichletMeasure_apply lam_pos]
    norm_num [Fin.sum_univ_succ]
  rw [ReadData.posteriorMean, evidence_sum, div_one, Fintype.sum_prod_type,
    Fintype.sum_eq_single Z₀ fun s hs ↦ absurd (origins_eq s) hs, hE,
    Finset.sum_pair (by decide), hnum, hnum]
  norm_num [beta_six_seven, beta_five_eight]
  rw [← mul_add, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num


/-! #### Two consistent samples share `α` -/

/-- Two samples with one read each, read probabilities `10 d + j + 11`. -/
noncomputable def P₂ : ReadData (Fin 2) 1 where
  reads _ := 1
  lik d _ j := 10 * (d : ℝ) + (j : ℝ) + 11

private theorem P₂_lik (d : Fin 2) (i : Fin (P₂.reads d)) (j : Fin 2) :
    P₂.lik d i j = 10 * (d : ℝ) + (j : ℝ) + 11 := rfl

/-- Both reads come from isoform `0`. -/
def Z₂ : P₂.Origins := fun _ _ ↦ 0

private theorem prod_P₂ {M : Type*} [CommMonoid M] (d : Fin 2) (f : Fin (P₂.reads d) → M) :
    ∏ i, f i = f ⟨0, Nat.one_pos⟩ :=
  Fin.prod_univ_one f

private theorem readLik_Z₂ : P₂.readLik Z₂ = 231 := by
  simp only [ReadData.readLik, Fin.prod_univ_two, prod_P₂, Z₂, P₂_lik]
  norm_num

/-- With both samples consistent the evidence uses the second moments
`E[α_0^2] = 2·3/(5·6) = 1/5` and `E[γ^2] = 5·6/(12·13) = 5/26`, so it is
`11 · 21 · (1/5) · (5/26) = 231/26`; the square `E[α_0]^2 = 4/25` of the mean differs from
`E[α_0^2]`. -/
example : P₂.evidence ![2, 3] 5 7 Z₂ (fun _ ↦ true) = ENNReal.ofReal (231 / 26) := by
  have hpt : ∀ θ : ((Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) × ℝ,
      P₂.jointWeight Z₂ (fun _ ↦ true) θ =
        (ENNReal.ofReal 231 * ∏ j, ENNReal.ofReal (θ.1.1 j) ^ (![2, 0] : Fin 2 → ℕ) j) * 1 *
          ENNReal.ofReal (θ.2 ^ 2 * (1 - θ.2) ^ 0) := fun θ ↦ by
    rw [ReadData.jointWeight, readLik_Z₂]
    simp only [seqLikelihood, Fin.prod_univ_two, prod_P₂, consistencyPrior, proportions, Z₂,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one, sq]
  rw [ReadData.evidence]
  simp_rw [hpt]
  rw [lintegral_paramPrior_split
    (f := fun α ↦ ENNReal.ofReal 231 * ∏ j, ENNReal.ofReal (α j) ^ (![2, 0] : Fin 2 → ℕ) j)
    (g := fun _ ↦ 1) (h := fun γ ↦ ENNReal.ofReal (γ ^ 2 * (1 - γ) ^ 0)) lam_pos (by norm_num)
    (by norm_num) ((measurable_prod_ofReal_pow _).const_mul _) measurable_const (by fun_prop),
    lintegral_const_mul _ (measurable_prod_ofReal_pow _), lintegral_dirichletMeasure_pow lam_pos,
    lintegral_betaMeasure_pow (by norm_num) (by norm_num)]
  have : IsProbabilityMeasure (dirichletMeasure (![2, 3] : Fin 2 → ℝ)) :=
    isProbabilityMeasure_dirichletMeasure lam_pos
  have hD : multiBeta (fun j ↦ (![2, 3] : Fin 2 → ℝ) j + ((![2, 0] : Fin 2 → ℕ) j : ℝ)) /
      multiBeta ![2, 3] = 1 / 5 := by
    norm_num [multiBeta, Fin.sum_univ_succ, Fin.prod_univ_succ, gamma_2, gamma_3, gamma_4, gamma_5,
        gamma_6, gamma_7, gamma_8, gamma_9, gamma_10, gamma_11, gamma_12, gamma_13, gamma_14]
  have hB : beta (5 + ((2 : ℕ) : ℝ)) (7 + ((0 : ℕ) : ℝ)) / beta 5 7 = 5 / 26 := by
    norm_num [beta, gamma_2, gamma_3, gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9,
        gamma_10, gamma_11, gamma_12, gamma_13, gamma_14]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [hD, hB, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! #### A sample outside the group uses its own `β` -/

/-- One sample with one read, read probabilities `j + 11`. -/
noncomputable def P₁ : ReadData Unit 1 where
  reads _ := 1
  lik _ _ j := (j : ℝ) + 11

private theorem P₁_lik (d : Unit) (i : Fin (P₁.reads d)) (j : Fin 2) :
    P₁.lik d i j = (j : ℝ) + 11 := rfl

private theorem prod_P₁ {M : Type*} [CommMonoid M] (d : Unit) (f : Fin (P₁.reads d) → M) :
    ∏ i, f i = f ⟨0, Nat.one_pos⟩ :=
  Fin.prod_univ_one f

/-- The read comes from isoform `1`. -/
def Z₁' : P₁.Origins := fun _ _ ↦ 1

/-- With the sample outside the group the evidence is `12 · E[β_1] · E[1 - γ]`, that is
`12 · (3/5) · (7/12) = 21/5`. -/
example : P₁.evidence ![2, 3] 5 7 Z₁' (fun _ ↦ false) = ENNReal.ofReal (21 / 5) := by
  have hpt : ∀ θ : ((Fin 2 → ℝ) × (Unit → Fin 2 → ℝ)) × ℝ,
      P₁.jointWeight Z₁' (fun _ ↦ false) θ =
        1 * (ENNReal.ofReal 12 * ENNReal.ofReal (θ.1.2 () 1)) *
          ENNReal.ofReal (θ.2 ^ 0 * (1 - θ.2) ^ 1) := fun θ ↦ by
    simp only [ReadData.jointWeight, ReadData.readLik, seqLikelihood, Fintype.prod_unique,
      prod_P₁, consistencyPrior, proportions, Z₁', Bool.false_eq_true, ↓reduceIte, pow_zero,
      pow_one, one_mul, P₁_lik]
    norm_num
  rw [ReadData.evidence]
  simp_rw [hpt]
  have : IsProbabilityMeasure (dirichletMeasure (![2, 3] : Fin 2 → ℝ)) :=
    isProbabilityMeasure_dirichletMeasure lam_pos
  have hm : Measurable fun θ : Fin 2 → ℝ ↦ ENNReal.ofReal (θ 1) :=
    ENNReal.measurable_ofReal.comp (measurable_pi_apply 1)
  have hm' : Measurable fun β : Unit → Fin 2 → ℝ ↦ ENNReal.ofReal (β () 1) :=
    hm.comp (measurable_pi_apply ())
  have hev := (measurePreserving_eval (fun _ : Unit ↦ dirichletMeasure (![2, 3] : Fin 2 → ℝ))
    ()).lintegral_comp hm
  simp only [Function.eval] at hev
  rw [lintegral_paramPrior_split (f := fun _ ↦ 1)
    (g := fun β ↦ ENNReal.ofReal 12 * ENNReal.ofReal (β () 1))
    (h := fun γ ↦ ENNReal.ofReal (γ ^ 0 * (1 - γ) ^ 1)) lam_pos (by norm_num) (by norm_num)
    measurable_const (hm'.const_mul _) (by fun_prop), lintegral_const_mul _ hm', hev,
    lintegral_dirichletMeasure_apply lam_pos, lintegral_betaMeasure_pow (by norm_num)
      (by norm_num)]
  have hB : beta (5 + ((0 : ℕ) : ℝ)) (7 + ((1 : ℕ) : ℝ)) / beta 5 7 = 7 / 12 := by
    norm_num [beta, gamma_2, gamma_3, gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9,
        gamma_10, gamma_11, gamma_12, gamma_13, gamma_14]
  have hM : (![2, 3] : Fin 2 → ℝ) 1 / ∑ j, (![2, 3] : Fin 2 → ℝ) j = 3 / 5 := by
    norm_num [Fin.sum_univ_succ]
  simp only [lintegral_const, measure_univ, mul_one, one_mul]
  rw [hB, hM, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! #### The joint weight at one parameter point -/

/-- At `α = (1/3, 2/3)`, `β = (1/4, 3/4)` and `γ = 2/7`, a read from isoform `1` of a sample
outside the group weighs `12 · β_1 · (1 - γ) = 12 · (3/4) · (5/7)`. -/
example : P₁.jointWeight Z₁' (fun _ ↦ false) ((![1 / 3, 2 / 3], fun _ ↦ ![1 / 4, 3 / 4]), 2 / 7) =
    ENNReal.ofReal (12 * (3 / 4) * (5 / 7)) := by
  simp only [ReadData.jointWeight, ReadData.readLik, seqLikelihood, Fintype.prod_unique, prod_P₁,
    consistencyPrior, proportions, Z₁', Bool.false_eq_true, ↓reduceIte, P₁_lik]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The same point with the sample consistent weighs `12 · α_1 · γ = 12 · (2/3) · (2/7)`. -/
example : P₁.jointWeight Z₁' (fun _ ↦ true) ((![1 / 3, 2 / 3], fun _ ↦ ![1 / 4, 3 / 4]), 2 / 7) =
    ENNReal.ofReal (12 * (2 / 3) * (2 / 7)) := by
  simp only [ReadData.jointWeight, ReadData.readLik, seqLikelihood, Fintype.prod_unique, prod_P₁,
    consistencyPrior, proportions, Z₁', ↓reduceIte, P₁_lik]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! #### A single-isoform gene with one read -/

/-- One sample, one isoform, one read with probability `11`. -/
noncomputable def Pₛ : ReadData Unit 0 where
  reads _ := 1
  lik _ _ _ := 11

/-- The only assignment of origins. -/
def Zₛ : Pₛ.Origins := fun _ _ ↦ 0

private theorem originsₛ (s : Pₛ.Origins) : s = Zₛ := by
  funext d i
  exact Subsingleton.elim (α := Fin 1) _ _

private theorem prod_Pₛ {M : Type*} [CommMonoid M] (d : Unit) (f : Fin (Pₛ.reads d) → M) :
    ∏ i, f i = f ⟨0, Nat.one_pos⟩ :=
  Fin.prod_univ_one f

private theorem readLikₛ : Pₛ.readLik Zₛ = 11 := by
  rw [ReadData.readLik, Fintype.prod_unique, prod_Pₛ]
  rfl

private theorem lamₛ_pos : ∀ j, 0 < (![2] : Fin 1 → ℝ) j := by
  intro j
  fin_cases j
  norm_num

private theorem dirₛ_pow (k : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (θ 0) ^ k ∂dirichletMeasure (![2] : Fin 1 → ℝ) = 1 := by
  have : IsProbabilityMeasure (dirichletMeasure fun j ↦ (![2] : Fin 1 → ℝ) j + k) :=
    isProbabilityMeasure_dirichletMeasure fun j ↦ by have := lamₛ_pos j; positivity
  have h := congrArg (fun μ : Measure (Fin 1 → ℝ) ↦ μ Set.univ)
    (withDensity_prod_pow_dirichletMeasure lamₛ_pos fun _ ↦ k)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
    measure_univ, smul_eq_mul, mul_one, Fin.prod_univ_succ, Fin.prod_univ_zero] at h
  rw [h]
  have hG : Real.Gamma (2 + k) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp [multiBeta, hG]

private theorem measurable_αₛ : Measurable fun θ : Fin 1 → ℝ ↦ ENNReal.ofReal (θ 0) :=
  ENNReal.measurable_ofReal.comp (measurable_pi_apply 0)

private theorem βₛ_mean :
    ∫⁻ β, ENNReal.ofReal 11 * ENNReal.ofReal (β () 0)
      ∂Measure.pi (fun _ : Unit ↦ dirichletMeasure (![2] : Fin 1 → ℝ)) = ENNReal.ofReal 11 := by
  have : IsProbabilityMeasure (dirichletMeasure (![2] : Fin 1 → ℝ)) :=
    isProbabilityMeasure_dirichletMeasure lamₛ_pos
  have hev := (measurePreserving_eval (fun _ : Unit ↦ dirichletMeasure (![2] : Fin 1 → ℝ))
    ()).lintegral_comp measurable_αₛ
  simp only [Function.eval] at hev
  have hm' : Measurable fun β : Unit → Fin 1 → ℝ ↦ ENNReal.ofReal (β () 0) :=
    measurable_αₛ.comp (measurable_pi_apply ())
  rw [lintegral_const_mul _ hm', hev]
  simpa using congrArg (ENNReal.ofReal 11 * ·) (dirₛ_pow 1)

private theorem beta_true : beta (5 + ((1 : ℕ) : ℝ)) (7 + ((0 : ℕ) : ℝ)) / beta 5 7 = 5 / 12 := by
  norm_num [beta, gamma_2, gamma_3, gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9, gamma_10,
      gamma_11, gamma_12, gamma_13, gamma_14]

private theorem beta_false : beta (5 + ((0 : ℕ) : ℝ)) (7 + ((1 : ℕ) : ℝ)) / beta 5 7 = 7 / 12 := by
  norm_num [beta, gamma_2, gamma_3, gamma_4, gamma_5, gamma_6, gamma_7, gamma_8, gamma_9, gamma_10,
      gamma_11, gamma_12, gamma_13, gamma_14]

private theorem numₛ_true : ∫⁻ θ, ENNReal.ofReal (θ.1.1 0) * Pₛ.jointWeight Zₛ (fun _ ↦ true) θ
    ∂paramPrior ![2] 5 7 = ENNReal.ofReal (11 * (5 / 12)) := by
  have hpt : ∀ θ : ((Fin 1 → ℝ) × (Unit → Fin 1 → ℝ)) × ℝ,
      ENNReal.ofReal (θ.1.1 0) * Pₛ.jointWeight Zₛ (fun _ ↦ true) θ =
        ENNReal.ofReal 11 * ENNReal.ofReal (θ.1.1 0) ^ 2 * 1 *
          ENNReal.ofReal (θ.2 ^ 1 * (1 - θ.2) ^ 0) := fun θ ↦ by
    simp only [ReadData.jointWeight, readLikₛ, seqLikelihood, Fintype.prod_unique, prod_Pₛ,
      consistencyPrior, proportions, Zₛ, ↓reduceIte, pow_zero, pow_one, mul_one]
    ring
  simp_rw [hpt]
  have : IsProbabilityMeasure (dirichletMeasure (![2] : Fin 1 → ℝ)) :=
    isProbabilityMeasure_dirichletMeasure lamₛ_pos
  rw [lintegral_paramPrior_split (f := fun α ↦ ENNReal.ofReal 11 * ENNReal.ofReal (α 0) ^ 2)
    (g := fun _ ↦ 1) (h := fun γ ↦ ENNReal.ofReal (γ ^ 1 * (1 - γ) ^ 0)) lamₛ_pos (by norm_num)
    (by norm_num) ((measurable_αₛ.pow_const _).const_mul _) measurable_const (by fun_prop),
    lintegral_const_mul _ (measurable_αₛ.pow_const _), dirₛ_pow,
    lintegral_betaMeasure_pow (by norm_num) (by norm_num), beta_true]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_mul (by norm_num)]

private theorem numₛ_false : ∫⁻ θ, ENNReal.ofReal (θ.1.1 0) * Pₛ.jointWeight Zₛ (fun _ ↦ false) θ
    ∂paramPrior ![2] 5 7 = ENNReal.ofReal (11 * (7 / 12)) := by
  have hpt : ∀ θ : ((Fin 1 → ℝ) × (Unit → Fin 1 → ℝ)) × ℝ,
      ENNReal.ofReal (θ.1.1 0) * Pₛ.jointWeight Zₛ (fun _ ↦ false) θ =
        ENNReal.ofReal (θ.1.1 0) * (ENNReal.ofReal 11 * ENNReal.ofReal (θ.1.2 () 0)) *
          ENNReal.ofReal (θ.2 ^ 0 * (1 - θ.2) ^ 1) := fun θ ↦ by
    simp only [ReadData.jointWeight, readLikₛ, seqLikelihood, Fintype.prod_unique, prod_Pₛ,
      consistencyPrior, proportions, Zₛ, Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one,
      one_mul]
    have hd : (default : Unit) = () := rfl
    simp only [hd]
    ring
  simp_rw [hpt]
  rw [lintegral_paramPrior_split (f := fun α ↦ ENNReal.ofReal (α 0))
    (g := fun β ↦ ENNReal.ofReal 11 * ENNReal.ofReal (β () 0))
    (h := fun γ ↦ ENNReal.ofReal (γ ^ 0 * (1 - γ) ^ 1)) lamₛ_pos (by norm_num) (by norm_num)
    measurable_αₛ ((measurable_αₛ.comp (measurable_pi_apply ())).const_mul _) (by fun_prop),
    βₛ_mean, lintegral_betaMeasure_pow (by norm_num) (by norm_num), beta_false]
  have h1 := dirₛ_pow 1
  simp only [pow_one] at h1
  rw [h1, one_mul, ← ENNReal.ofReal_mul (by norm_num)]

private theorem evidenceₛ_true :
    Pₛ.evidence ![2] 5 7 Zₛ (fun _ ↦ true) = ENNReal.ofReal (11 * (5 / 12)) := by
  have hpt : ∀ θ : ((Fin 1 → ℝ) × (Unit → Fin 1 → ℝ)) × ℝ,
      Pₛ.jointWeight Zₛ (fun _ ↦ true) θ =
        ENNReal.ofReal 11 * ENNReal.ofReal (θ.1.1 0) ^ 1 * 1 *
          ENNReal.ofReal (θ.2 ^ 1 * (1 - θ.2) ^ 0) := fun θ ↦ by
    simp only [ReadData.jointWeight, readLikₛ, seqLikelihood, Fintype.prod_unique, prod_Pₛ,
      consistencyPrior, proportions, Zₛ, ↓reduceIte, pow_zero, pow_one, mul_one]
  rw [ReadData.evidence]
  simp_rw [hpt]
  have : IsProbabilityMeasure (dirichletMeasure (![2] : Fin 1 → ℝ)) :=
    isProbabilityMeasure_dirichletMeasure lamₛ_pos
  rw [lintegral_paramPrior_split (f := fun α ↦ ENNReal.ofReal 11 * ENNReal.ofReal (α 0) ^ 1)
    (g := fun _ ↦ 1) (h := fun γ ↦ ENNReal.ofReal (γ ^ 1 * (1 - γ) ^ 0)) lamₛ_pos (by norm_num)
    (by norm_num) ((measurable_αₛ.pow_const _).const_mul _) measurable_const (by fun_prop),
    lintegral_const_mul _ (measurable_αₛ.pow_const _), dirₛ_pow,
    lintegral_betaMeasure_pow (by norm_num) (by norm_num), beta_true]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_mul (by norm_num)]

private theorem evidenceₛ_false :
    Pₛ.evidence ![2] 5 7 Zₛ (fun _ ↦ false) = ENNReal.ofReal (11 * (7 / 12)) := by
  have hpt : ∀ θ : ((Fin 1 → ℝ) × (Unit → Fin 1 → ℝ)) × ℝ,
      Pₛ.jointWeight Zₛ (fun _ ↦ false) θ =
        1 * (ENNReal.ofReal 11 * ENNReal.ofReal (θ.1.2 () 0)) *
          ENNReal.ofReal (θ.2 ^ 0 * (1 - θ.2) ^ 1) := fun θ ↦ by
    simp only [ReadData.jointWeight, readLikₛ, seqLikelihood, Fintype.prod_unique, prod_Pₛ,
      consistencyPrior, proportions, Zₛ, Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one,
      one_mul]
  rw [ReadData.evidence]
  simp_rw [hpt]
  have : IsProbabilityMeasure (dirichletMeasure (![2] : Fin 1 → ℝ)) :=
    isProbabilityMeasure_dirichletMeasure lamₛ_pos
  rw [lintegral_paramPrior_split (f := fun _ ↦ 1)
    (g := fun β ↦ ENNReal.ofReal 11 * ENNReal.ofReal (β () 0))
    (h := fun γ ↦ ENNReal.ofReal (γ ^ 0 * (1 - γ) ^ 1)) lamₛ_pos (by norm_num) (by norm_num)
    measurable_const ((measurable_αₛ.comp (measurable_pi_apply ())).const_mul _) (by fun_prop),
    βₛ_mean, lintegral_betaMeasure_pow (by norm_num) (by norm_num), beta_false]
  simp only [lintegral_const, measure_univ, one_mul]
  rw [← ENNReal.ofReal_mul (by norm_num)]

private theorem evidenceₛ_sum :
    ∑ s : Pₛ.Origins × (Unit → Bool), Pₛ.evidence ![2] 5 7 s.1 s.2 = ENNReal.ofReal 11 := by
  have hE : (univ : Finset (Unit → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by decide
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single Zₛ fun s hs ↦ absurd (originsₛ s) hs, hE,
    Finset.sum_pair (by decide), evidenceₛ_true, evidenceₛ_false,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- With a single isoform the evidences of `E = 1` and `E = 0` are `11 · 5/12` and `11 · 7/12`,
so the posterior of `E = 1` is `(11 · 5/12) / 11 = 5/12`. -/
example : Pₛ.latentPosterior ![2] 5 7 Zₛ (fun _ ↦ true) = ENNReal.ofReal (5 / 12) := by
  rw [ReadData.latentPosterior, evidenceₛ_sum, evidenceₛ_true,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- With a single isoform the posterior mean of `α_0` is `(11 · 5/12 + 11 · 7/12) / 11 = 1`. -/
example : Pₛ.posteriorMean ![2] 5 7 0 = 1 := by
  have hE : (univ : Finset (Unit → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by decide
  rw [ReadData.posteriorMean, evidenceₛ_sum, Fintype.sum_prod_type,
    Fintype.sum_eq_single Zₛ fun s hs ↦ absurd (originsₛ s) hs, hE, Finset.sum_pair (by decide),
    numₛ_true, numₛ_false, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

end DomainsTest.Biology.Transcriptomics.ConsistentGroupIsoformProportions
