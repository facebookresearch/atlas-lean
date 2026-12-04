/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric and negative binomial numbers of trials

In independent trials that each succeed with probability `p`, the number `D` of trials up to and
including the `r`-th success has the negative binomial law on `{r, r + 1, …}`,

`P(D = d) = C(d - 1, r - 1) p ^ r (1 - p) ^ (d - r)` for `d ≥ r`,

and for `r = 1` the geometric law `P(D = d) = p (1 - p) ^ (d - 1)` for `d ≥ 1`. In a hidden
Markov model these are the laws of the number of consecutive positions spent in a state with exit
probability `p`, and in a chain of `r` such states (Reynolds et al. 2008). The law of `D` is the
failure-count law `negBinomialPMF r p` of
`MathlibExt.Probability.Distributions.NegativeBinomialSplitting` shifted by `r`.

## Main definitions

* `ProbabilityTheory.negBinomialTrialsPMF r p d`: the mass `C(d - 1, r - 1) p ^ r (1 - p) ^ (d - r)`
  for `d ≥ r`, and `0` for `d < r`.
* `ProbabilityTheory.geometricTrialsPMF p d`: the mass `p (1 - p) ^ (d - 1)` for `d ≥ 1`, and `0`
  for `d = 0`.

## Main results

* `negBinomialTrialsPMF_add_eq_negBinomialPMF`: the shift of `negBinomialPMF r p` by `r`.
* `hasSum_negBinomialTrialsPMF`, `hasSum_mul_negBinomialTrialsPMF`: normalization and mean `r / p`.
* `negBinomialTrialsPMF_pos`, `le_of_forall_negBinomialTrialsPMF_le`: for `0 < p < 1` every
  `d ≥ r` has positive mass, and every mode is at least `r`.
* `negBinomialTrialsPMF_succ_succ`: the first-trial recursion.
* `sum_negBinomialTrialsPMF_mul_geometricTrialsPMF`,
  `measureReal_sum_eq_negBinomialTrialsPMF`: a sum of `r` independent geometric numbers of trials
  is negative binomial.
* `geometricTrialsPMF_lt_of_ne_one`, `hasSum_mul_geometricTrialsPMF`,
  `geometricTrialsPMF_pos`: the geometric law has the unique mode `1`, mean `1 / p`, and positive
  mass at every `d ≥ 1` for `0 < p < 1`.

## References

* S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and
  signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008),
  e1000213, Background, "Duration modeling".
-/

@[expose] public section

open MeasureTheory Finset
open scoped Nat

namespace ProbabilityTheory

/-- **Negative binomial number of trials.** For `r d : ℕ` and `p : ℝ`,
`negBinomialTrialsPMF r p d = C(d - 1, r - 1) p ^ r (1 - p) ^ (d - r)` if `r ≤ d`, and
`negBinomialTrialsPMF r p d = 0` if `d < r`, with natural-number subtraction. At `r = 0` the
value is `(1 - p) ^ d` for every `d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
noncomputable def negBinomialTrialsPMF (r : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  if r ≤ d then ((d - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (d - r) else 0

/-- **Geometric number of trials.** For `p : ℝ`, `geometricTrialsPMF p 0 = 0` and
`geometricTrialsPMF p (d + 1) = p (1 - p) ^ d`, that is, `p (1 - p) ^ (d - 1)` at `d ≥ 1`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
noncomputable def geometricTrialsPMF (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => p * (1 - p) ^ d

/-- **The geometric law is the negative binomial law with `r = 1`.** For every `p : ℝ`,
`negBinomialTrialsPMF 1 p = geometricTrialsPMF p`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem negBinomialTrialsPMF_one (p : ℝ) : negBinomialTrialsPMF 1 p = geometricTrialsPMF p := by
  funext d
  cases d with
  | zero => simp [negBinomialTrialsPMF, geometricTrialsPMF]
  | succ d => simp [negBinomialTrialsPMF, geometricTrialsPMF]

/-- **No mass at fewer than `r` trials.** For `r d : ℕ` with `d < r` and every `p : ℝ`,
`negBinomialTrialsPMF r p d = 0`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem negBinomialTrialsPMF_of_lt {r d : ℕ} (p : ℝ) (h : d < r) :
    negBinomialTrialsPMF r p d = 0 := by
  simp [negBinomialTrialsPMF, not_le.2 h]

/-- **Mass at exactly `r` trials.** For `r : ℕ` and `p : ℝ`,
`negBinomialTrialsPMF r p r = p ^ r`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem negBinomialTrialsPMF_self (r : ℕ) (p : ℝ) : negBinomialTrialsPMF r p r = p ^ r := by
  simp [negBinomialTrialsPMF]

/-- **Trials are failures plus successes.** For `r ≥ 1`, `p : ℝ` and `k : ℕ`,
`negBinomialTrialsPMF r p (r + k) = negBinomialPMF r p k`, the negative binomial mass of `k`
failures before the `r`-th success.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem negBinomialTrialsPMF_add_eq_negBinomialPMF {r : ℕ} (hr : 1 ≤ r) (p : ℝ) (k : ℕ) :
    negBinomialTrialsPMF r p (r + k) = negBinomialPMF r p k := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have h1 : m + 1 + k - 1 = m + k := by omega
  have h2 : m + 1 + k - (m + 1) = k := by omega
  have hpoch : (ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) = (k ! : ℝ) * ((m + k).choose k : ℝ) := by
    rw [ascPochhammer_nat_eq_natCast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hk : (k ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  unfold negBinomialTrialsPMF negBinomialPMF
  rw [ite_eq_left (by omega), h1, h2, Nat.add_sub_cancel, Real.rpow_natCast, hpoch,
    Nat.choose_symm_add]
  field_simp

/-- **Nonnegativity.** For `r : ℕ`, `0 ≤ p ≤ 1` and `d : ℕ`, `0 ≤ negBinomialTrialsPMF r p d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem negBinomialTrialsPMF_nonneg (r : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) :
    0 ≤ negBinomialTrialsPMF r p d := by
  have h1 : 0 ≤ 1 - p := by linarith
  unfold negBinomialTrialsPMF
  split_ifs <;> positivity

/-- **Every number of trials from `r` on has positive mass.** For `r d : ℕ` with `r ≤ d` and
`0 < p < 1`, `0 < negBinomialTrialsPMF r p d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem negBinomialTrialsPMF_pos {r d : ℕ} (hrd : r ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < negBinomialTrialsPMF r p d := by
  have h1 : 0 < 1 - p := by linarith
  have hc : 0 < (d - 1).choose (r - 1) := Nat.choose_pos (by omega)
  have hc' : (0 : ℝ) < ((d - 1).choose (r - 1) : ℝ) := by exact_mod_cast hc
  unfold negBinomialTrialsPMF
  rw [ite_eq_left hrd]
  positivity

/-- **Normalization.** For `r ≥ 1` and `0 < p ≤ 1` the masses `negBinomialTrialsPMF r p d`,
`d ∈ ℕ`, sum to `1`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem hasSum_negBinomialTrialsPMF {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (negBinomialTrialsPMF r p) 1 := by
  have h := hasSum_negBinomialPMF (r := (r : ℝ)) (by exact_mod_cast hr) hp hp1
  rw [← hasSum_nat_add_iff' r]
  have hz : ∑ i ∈ range r, negBinomialTrialsPMF r p i = 0 :=
    sum_eq_zero fun i hi => negBinomialTrialsPMF_of_lt p (mem_range.1 hi)
  rw [hz, sub_zero]
  convert h using 1
  funext k
  rw [add_comm k r, negBinomialTrialsPMF_add_eq_negBinomialPMF hr]

/-- **Mean number of trials.** For `r ≥ 1` and `0 < p ≤ 1`,
`∑ d, d · negBinomialTrialsPMF r p d = r / p`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling" (the mean `1 / p` at `r = 1`). -/
theorem hasSum_mul_negBinomialTrialsPMF {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) :
    HasSum (fun d : ℕ => (d : ℝ) * negBinomialTrialsPMF r p d) (r / p) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hq : ‖1 - p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one (k + 1) hq).mul_left
    (((k + 1 : ℕ) : ℝ) * p ^ (k + 1))
  rw [← hasSum_nat_add_iff' (k + 1)]
  have hz : ∑ i ∈ range (k + 1), (i : ℝ) * negBinomialTrialsPMF (k + 1) p i = 0 :=
    sum_eq_zero fun i hi => by rw [negBinomialTrialsPMF_of_lt p (mem_range.1 hi), mul_zero]
  rw [hz, sub_zero]
  have hv : ((k + 1 : ℕ) : ℝ) * p ^ (k + 1) * (1 / (1 - (1 - p)) ^ (k + 1 + 1)) =
      ((k + 1 : ℕ) : ℝ) / p := by
    rw [sub_sub_cancel]
    field_simp
    ring
  rw [hv] at hs
  convert hs using 1
  funext n
  have hle : k + 1 ≤ n + (k + 1) := by omega
  have h1 : n + (k + 1) - 1 = n + k := by omega
  have h2 : n + (k + 1) - (k + 1) = n := by omega
  have hc : ((n + k + 1 : ℕ) : ℝ) * ((n + k).choose k : ℝ) =
      ((n + (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + k) k
  unfold negBinomialTrialsPMF
  rw [ite_eq_left hle, h1, h2, Nat.add_sub_cancel]
  calc ((n + (k + 1) : ℕ) : ℝ) * (((n + k).choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ n)
      = (((n + k + 1 : ℕ) : ℝ) * ((n + k).choose k : ℝ)) * p ^ (k + 1) * (1 - p) ^ n := by
        push_cast
        ring
    _ = _ := by
        rw [hc]
        ring

/-- **Every mode is at least `r`.** For `r d : ℕ` and `0 < p`, if
`negBinomialTrialsPMF r p e ≤ negBinomialTrialsPMF r p d` for every `e : ℕ`, then `r ≤ d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling" (the mode `1` at `r = 1`). -/
theorem le_of_forall_negBinomialTrialsPMF_le {r d : ℕ} {p : ℝ} (hp : 0 < p)
    (hd : ∀ e, negBinomialTrialsPMF r p e ≤ negBinomialTrialsPMF r p d) : r ≤ d := by
  by_contra h
  have h1 := hd r
  rw [negBinomialTrialsPMF_of_lt p (not_le.1 h), negBinomialTrialsPMF_self] at h1
  exact absurd h1 (not_le.2 (pow_pos hp r))

/-- **First-trial recursion.** For `r ≥ 1`, `p : ℝ` and `d : ℕ`,
`negBinomialTrialsPMF (r + 1) p (d + 1)` equals
`(1 - p) · negBinomialTrialsPMF (r + 1) p d + p · negBinomialTrialsPMF r p d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem negBinomialTrialsPMF_succ_succ {r : ℕ} (hr : 1 ≤ r) (p : ℝ) (d : ℕ) :
    negBinomialTrialsPMF (r + 1) p (d + 1) =
      (1 - p) * negBinomialTrialsPMF (r + 1) p d + p * negBinomialTrialsPMF r p d := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  unfold negBinomialTrialsPMF
  rcases lt_trichotomy d (k + 1) with hlt | heq | hgt
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  · subst heq
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_self, pow_zero, Nat.cast_one]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, d = k + 2 + m := ⟨d - (k + 2), by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have e1 : k + 2 + m + 1 - 1 = (k + 1 + m) + 1 := by omega
    have e2 : k + 2 + m - 1 = k + 1 + m := by omega
    have e3 : k + 2 + m + 1 - (k + 1 + 1) = m + 1 := by omega
    have e4 : k + 2 + m - (k + 1 + 1) = m := by omega
    have e5 : k + 2 + m - (k + 1) = m + 1 := by omega
    have hpas : (((k + 1 + m) + 1).choose (k + 1) : ℝ) =
        ((k + 1 + m).choose k : ℝ) + ((k + 1 + m).choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ' (k + 1 + m) k
    rw [e1, e2, e3, e4, e5, Nat.add_sub_cancel, Nat.add_sub_cancel, hpas]
    ring

/-- **First-trial recursion of the geometric law.** For `p : ℝ` and `n : ℕ`,
`geometricTrialsPMF p (n + 1) = (1 - p) · geometricTrialsPMF p n + p · [n = 0]`, where
`[n = 0]` is `1` if `n = 0` and `0` otherwise.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem geometricTrialsPMF_succ (p : ℝ) (n : ℕ) :
    geometricTrialsPMF p (n + 1) = (1 - p) * geometricTrialsPMF p n + if n = 0 then p else 0 := by
  cases n with
  | zero => simp [geometricTrialsPMF]
  | succ n =>
    simp only [geometricTrialsPMF, Nat.add_one_ne_zero, ↓reduceIte, add_zero]
    ring

/-- **Convolution with one more geometric number of trials.** For `r ≥ 1`, `p : ℝ` and `d : ℕ`,
`∑_{j ≤ d} negBinomialTrialsPMF r p j · geometricTrialsPMF p (d - j)` equals
`negBinomialTrialsPMF (r + 1) p d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem sum_negBinomialTrialsPMF_mul_geometricTrialsPMF {r : ℕ} (hr : 1 ≤ r) (p : ℝ) (d : ℕ) :
    ∑ j ∈ range (d + 1), negBinomialTrialsPMF r p j * geometricTrialsPMF p (d - j) =
      negBinomialTrialsPMF (r + 1) p d := by
  induction d with
  | zero =>
    simp [geometricTrialsPMF, negBinomialTrialsPMF_of_lt p (show 0 < r + 1 by omega)]
  | succ d ih =>
    rw [sum_range_succ, Nat.sub_self, geometricTrialsPMF, mul_zero, add_zero,
      negBinomialTrialsPMF_succ_succ hr, ← ih, mul_sum]
    have h : ∀ j ∈ range (d + 1), negBinomialTrialsPMF r p j * geometricTrialsPMF p (d + 1 - j) =
        (1 - p) * (negBinomialTrialsPMF r p j * geometricTrialsPMF p (d - j)) +
          if j = d then p * negBinomialTrialsPMF r p d else 0 := by
      intro j hj
      have hj' : d + 1 - j = d - j + 1 := by have := mem_range.1 hj; omega
      rw [hj', geometricTrialsPMF_succ]
      by_cases hjd : j = d
      · subst hjd
        simp
        ring
      · have : d - j ≠ 0 := by have := mem_range.1 hj; omega
        simp only [this, hjd, ↓reduceIte]
        ring
    rw [sum_congr rfl h, sum_add_distrib, sum_ite_eq' (range (d + 1)) d,
      ite_eq_left (self_mem_range_succ d)]

/-- **A sum of independent geometric numbers of trials is negative binomial.** Let
`G 0, G 1, …` be independent measurable `ℕ`-valued random variables on a probability space with
`μ (G i = d) = geometricTrialsPMF p d` for every `i` and `d`. Then for every
`r ≥ 1` and `d : ℕ`, `μ (G 0 + ⋯ + G (r - 1) = d) = negBinomialTrialsPMF r p d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem measureReal_sum_eq_negBinomialTrialsPMF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → Ω → ℕ} (hmeas : ∀ i, Measurable (G i))
    (hind : iIndepFun G μ) {p : ℝ}
    (hlaw : ∀ i d, μ.real (G i ⁻¹' {d}) = geometricTrialsPMF p d) {r : ℕ} (hr : 1 ≤ r)
    (d : ℕ) : μ.real {ω | ∑ i ∈ range r, G i ω = d} = negBinomialTrialsPMF r p d := by
  induction r, hr using Nat.le_induction generalizing d with
  | base =>
    simp only [sum_range_one, negBinomialTrialsPMF_one]
    exact hlaw 0 d
  | succ r hr ih =>
    set X : Ω → ℕ := fun ω => ∑ i ∈ range r, G i ω with hX
    have hXm : Measurable X := by
      simpa [hX] using Finset.measurable_sum (range r) fun i _ => hmeas i
    have hXY : IndepFun X (G r) μ := by
      have h := hind.indepFun_finsetSum_of_notMem hmeas (notMem_range_self (n := r))
      have hfun : (∑ j ∈ range r, G j) = X := by
        funext ω
        simp [hX, Finset.sum_apply]
      rwa [hfun] at h
    have hinter (i j : ℕ) :
        μ.real (X ⁻¹' {i} ∩ G r ⁻¹' {j}) = negBinomialTrialsPMF r p i * geometricTrialsPMF p j := by
      have hXi : μ.real (X ⁻¹' {i}) = negBinomialTrialsPMF r p i := ih i
      rw [← hlaw r j, ← hXi]
      simpa only [measureReal_def, ENNReal.toReal_mul] using
        congrArg ENNReal.toReal
          (hXY.measure_inter_preimage_eq_mul {i} {j}
            (measurableSet_singleton i) (measurableSet_singleton j))
    have hpart : {ω | ∑ i ∈ range (r + 1), G i ω = d} =
        ⋃ i ∈ range (d + 1), (X ⁻¹' {i} ∩ G r ⁻¹' {d - i}) := by
      ext ω
      simp only [sum_range_succ, Set.mem_ofPred_eq, Set.mem_iUnion, mem_range,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hX]
      constructor
      · intro h
        refine ⟨∑ i ∈ range r, G i ω, by omega, rfl, ?_⟩
        omega
      · rintro ⟨i, hi, hxi, hyi⟩
        omega
    have hd : Set.PairwiseDisjoint (↑(range (d + 1)))
        (fun i => X ⁻¹' {i} ∩ G r ⁻¹' {d - i}) := by
      intro i _ j _ hij
      apply Set.disjoint_left.mpr
      intro ω hwi hwj
      exact hij (hwi.1.symm.trans hwj.1)
    have hm (i : ℕ) (_hi : i ∈ range (d + 1)) :
        MeasurableSet (X ⁻¹' {i} ∩ G r ⁻¹' {d - i}) :=
      ((measurableSet_singleton i).preimage hXm).inter
        ((measurableSet_singleton (d - i)).preimage (hmeas r))
    rw [hpart, measureReal_biUnion_finset hd hm]
    simp_rw [hinter]
    exact sum_negBinomialTrialsPMF_mul_geometricTrialsPMF hr p d

/-- **Normalization of the geometric law.** For `0 < p ≤ 1` the masses `geometricTrialsPMF p d`,
`d ∈ ℕ`, sum to `1`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem hasSum_geometricTrialsPMF {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (geometricTrialsPMF p) 1 := by
  simpa [negBinomialTrialsPMF_one] using hasSum_negBinomialTrialsPMF le_rfl hp hp1

/-- **Mean of the geometric law.** For `0 < p ≤ 1`, `∑ d, d · geometricTrialsPMF p d = 1 / p`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem hasSum_mul_geometricTrialsPMF {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    HasSum (fun d : ℕ => (d : ℝ) * geometricTrialsPMF p d) (1 / p) := by
  simpa [negBinomialTrialsPMF_one] using hasSum_mul_negBinomialTrialsPMF le_rfl hp hp1

/-- **Arbitrarily long geometric durations.** For `0 < p < 1` and `d ≥ 1`,
`0 < geometricTrialsPMF p d`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem geometricTrialsPMF_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {d : ℕ} (hd : 1 ≤ d) :
    0 < geometricTrialsPMF p d := by
  rw [← negBinomialTrialsPMF_one]
  exact negBinomialTrialsPMF_pos hd hp hp1

/-- **The single most likely number of trials is one.** For `0 < p < 1` and every `d ≠ 1`,
`geometricTrialsPMF p d < geometricTrialsPMF p 1`, and `geometricTrialsPMF p 1 = p`.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
(2008), e1000213, Background, "Duration modeling". -/
theorem geometricTrialsPMF_lt_of_ne_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {d : ℕ}
    (hd : d ≠ 1) :
    geometricTrialsPMF p d < geometricTrialsPMF p 1 ∧ geometricTrialsPMF p 1 = p := by
  have h1 : geometricTrialsPMF p 1 = p := by simp [geometricTrialsPMF]
  refine ⟨?_, h1⟩
  rw [h1]
  cases d with
  | zero => simpa [geometricTrialsPMF] using hp
  | succ e =>
    have he : e ≠ 0 := by omega
    have hq : (1 - p) ^ e < 1 := pow_lt_one₀ (by linarith) (by linarith) he
    simp only [geometricTrialsPMF]
    nlinarith

end ProbabilityTheory
