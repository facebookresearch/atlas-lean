/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import MathlibExt.Probability.Statistics.FisherInformation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators unitInterval

namespace InformationTheory

-- This form of the power rule also covers a zero success or failure count.
private lemma power_mass_derivative {g : ℝ → ℝ} {p s : ℝ}
    (hg : HasDerivAt g s p) (hnz : g p ≠ 0) (k : ℕ) :
    HasDerivAt (fun t => g t ^ k) (g p ^ k * ((k : ℝ) * s / g p)) p := by
  apply (hg.pow k).congr_deriv
  cases k with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp [hnz]

-- c=1 gives an individual word; c=choose n k gives the count atom.
private lemma coin_atom_score {n k : ℕ} (hk : k ≤ n) {c p : ℝ}
    (hc : 0 < c) (hp : 0 < p) (hp' : p < 1) :
    deriv (fun t : ℝ => Real.log (c * t ^ k * (1 - t) ^ (n - k))) p =
      ((k : ℝ) - (n : ℝ) * p) / (p * (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  have h₁ : HasDerivAt (fun t : ℝ => t ^ k)
      (p ^ k * ((k : ℝ) * 1 / p)) p :=
    power_mass_derivative (hasDerivAt_id p) hp.ne' k
  have h₂ : HasDerivAt (fun t : ℝ => (1 - t) ^ (n - k))
      ((1 - p) ^ (n - k) * (((n - k : ℕ) : ℝ) * (-1) / (1 - p))) p :=
    power_mass_derivative ((hasDerivAt_id p).const_sub 1) hq.ne' (n - k)
  let v := c * p ^ k * (1 - p) ^ (n - k)
  let s := ((k : ℝ) - (n : ℝ) * p) / (p * (1 - p))
  have hv : 0 < v := mul_pos (mul_pos hc (pow_pos hp _)) (pow_pos hq _)
  have hm : HasDerivAt (fun t : ℝ => c * t ^ k * (1 - t) ^ (n - k))
      (v * s) p := by
    apply ((h₁.const_mul c).mul h₂).congr_deriv
    dsimp only [v, s]
    rw [Nat.cast_sub hk]
    field_simp [hp.ne', hq.ne']; ring
  calc
    _ = (v * s) / v := (hm.log hv.ne').deriv
    _ = s := by field_simp [hv.ne']

private lemma binomial_centered_mass_sum (n : ℕ) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) :
    (∑ k ∈ range (n + 1),
      ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
        ((k : ℝ) - (n : ℝ) * p) ^ 2) =
      (n : ℝ) * p * (1 - p) := by
  let q : unitInterval := ⟨p, hp.le, hp'.le⟩
  have hm : (∫ y : ℝ, y ∂Bin(ℝ, n, q)) = (q : ℝ) * n :=
    integral_of_hasLaw_binomial HasLaw.id
  have hv := variance_id_map_cast_binomial (n := n) (p := q)
  rw [variance_eq_integral (X := id) measurable_id.aemeasurable] at hv
  change (∫ y : ℝ, (y - ∫ z : ℝ, z ∂Bin(ℝ, n, q)) ^ 2 ∂Bin(ℝ, n, q)) =
    (n : ℝ) * (q : ℝ) * (1 - (q : ℝ)) at hv
  rw [hm, integral_map_cast_binomial, ← Nat.range_succ_eq_Iic] at hv
  simpa only [q, smul_eq_mul, mul_comm p (n : ℝ)] using hv

/-- **Counting successes preserves the Fisher information of a Bernoulli sample.**

At an interior success probability $p$, an ordered word of $n$ independent
Bernoulli trials is represented by its set of successful positions. Its mass
with $k$ successes is $p^k(1-p)^{n-k}$; the count atom has this mass times
$\binom nk$. Both log-likelihood derivatives equal $(k-np)/(p(1-p))$.
The Fisher information, the mass-weighted sum of squared scores, is
$n/(p(1-p))$ for each observation scheme.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.7(b), p. 663, asks to compare the Fisher information
in a Bernoulli sample and its binomial success count. The atom scores and both finite
information sums are evaluated here for parameters strictly between zero and one.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem binomial_count_fisher_information (n : ℕ) (p : ℝ)
    (hp : 0 < p) (hp' : p < 1) :
    let W := fun (t : ℝ) (k : ℕ) => t ^ k * (1 - t) ^ (n - k)
    let C := fun (t : ℝ) (k : ℕ) => (n.choose k : ℝ) * W t k
    let s := fun k : ℕ => ((k : ℝ) - (n : ℝ) * p) / (p * (1 - p))
    (∀ k ≤ n,
      deriv (fun t => Real.log (W t k)) p = s k ∧
      deriv (fun t => Real.log (C t k)) p = s k) ∧
    (∑ S : Finset (Fin n),
      W p S.card * (deriv (fun t => Real.log (W t S.card)) p) ^ 2) =
      (n : ℝ) / (p * (1 - p)) ∧
    (∑ k ∈ range (n + 1),
      C p k * (deriv (fun t => Real.log (C t k)) p) ^ 2) =
      (n : ℝ) / (p * (1 - p)) := by
  classical
  intro W C s
  have scores (k : ℕ) (hk : k ≤ n) :
      deriv (fun t => Real.log (W t k)) p = s k ∧
      deriv (fun t => Real.log (C t k)) p = s k := by
    constructor
    · simpa only [W, s, one_mul] using
        (coin_atom_score hk (c := 1) zero_lt_one hp hp')
    · have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
      simpa only [C, W, s, mul_assoc] using coin_atom_score hk hc hp hp'
  have hs : (∑ k ∈ range (n + 1), C p k * s k ^ 2) = (n : ℝ) / (p * (1 - p)) := by
    have hD : p * (1 - p) ≠ 0 := (mul_pos hp (sub_pos.mpr hp')).ne'
    calc
      _ = (∑ k ∈ range (n + 1),
          ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
            ((k : ℝ) - (n : ℝ) * p) ^ 2) / (p * (1 - p)) ^ 2 := by
        rw [sum_div]
        apply sum_congr rfl
        intro k _
        dsimp only [C, W, s]
        rw [div_pow]
        ring
      _ = _ := by
        rw [binomial_centered_mass_sum n hp hp']
        field_simp [hD, hp.ne', (sub_pos.mpr hp').ne']
  refine ⟨scores, ?_, ?_⟩
  · calc
      _ = ∑ S : Finset (Fin n), W p S.card * s S.card ^ 2 := by
        apply sum_congr rfl
        intro S _
        have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
        rw [(scores S.card hS).1]
      _ = ∑ k ∈ range (n + 1), C p k * s k ^ 2 := by
        rw [← powerset_univ, sum_powerset_apply_card (fun k => W p k * s k ^ 2)]
        simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, C, mul_assoc]
      _ = _ := hs
  · calc
      _ = ∑ k ∈ range (n + 1), C p k * s k ^ 2 := by
        apply sum_congr rfl
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [(scores k hkn).2]
      _ = _ := hs

-- A positive differentiable mass turns `(m')² / m` into `m · (log m)'²`.
private lemma sq_deriv_div_eq {m : ℝ → ℝ} {p : ℝ} (hd : DifferentiableAt ℝ m p)
    (h : m p ≠ 0) : deriv m p ^ 2 / m p = m p * deriv (fun t => Real.log (m t)) p ^ 2 := by
  rw [deriv.log hd h]; field_simp

/-- **Fisher information of a Bernoulli sample and of its success count.**

Let $n$ be a natural number and $0 < p < 1$. Under counting measure on the subsets $S$ of
`Fin n`, the family of masses $t^{|S|}(1-t)^{n-|S|}$ has Fisher information
(`FisherInformation.fisherInformation`) $n/(p(1-p))$ at $p$. Under counting measure on
`Fin (n + 1)`, the family of masses $\binom nk t^k(1-t)^{n-k}$ also has Fisher information
$n/(p(1-p))$ at $p$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.7(b), p. 663, asks to compare the Fisher information
in a Bernoulli sample and its binomial success count. Both values are computed here for
parameters strictly between zero and one.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem binomial_count_fisherInformation (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    MathlibExt.Probability.Statistics.FisherInformation.fisherInformation
        (Measure.count : Measure (Finset (Fin n)))
        (fun t S => t ^ S.card * (1 - t) ^ (n - S.card)) p = (n : ℝ) / (p * (1 - p)) ∧
    MathlibExt.Probability.Statistics.FisherInformation.fisherInformation
        (Measure.count : Measure (Fin (n + 1)))
        (fun t k => (n.choose k : ℝ) * (t ^ (k : ℕ) * (1 - t) ^ (n - k))) p =
      (n : ℝ) / (p * (1 - p)) := by
  have h := binomial_count_fisher_information n p hp hp'
  dsimp only at h
  obtain ⟨-, h1, h2⟩ := h
  have hq : 0 < 1 - p := sub_pos.mpr hp'
  simp only [MathlibExt.Probability.Statistics.FisherInformation.fisherInformation,
    integral_count]
  constructor
  · rw [← h1]
    refine sum_congr rfl fun S _ => sq_deriv_div_eq (by fun_prop) (by positivity)
  · rw [← h2, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => sq_deriv_div_eq (by fun_prop) ?_
    have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))
    positivity

end InformationTheory
