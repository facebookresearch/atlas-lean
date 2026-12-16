/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonBinomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Chernoff bound for the Poisson-binomial upper tail

* `PoissonBinomial.rate`: the Poisson Chernoff exponent `l ((1 + t) log (1 + t) - t)`.
* `poissonBinomialTail_le_exp_neg_rate`: for success probabilities `pᵢ ∈ [0, 1]` with sum `l`,
  `t ≥ 0` and an integer cutoff `n ≥ (1 + t) l`, the upper tail `P(∑ Xᵢ ≥ n)` is at most
  `exp (-rate l t)`.

The bound is exact in `m`; it uses neither a Poisson approximation nor an asymptotic regime.

Reference: E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012),
908–933, eq. (2.3), https://doi.org/10.1214/12-EJS698.
-/

@[expose] public section

namespace ProbabilityTheory

open Finset Real
open scoped BigOperators

/-- **Poisson Chernoff exponent.** For a mean `l` and a relative excess `t`, the exponent
`rate l t = l ((1 + t) log (1 + t) - t)`. It is used for `l > 0` and `t ≥ 0`. -/
noncomputable def PoissonBinomial.rate (l t : ℝ) : ℝ := l * ((1 + t) * log (1 + t) - t)

open PoissonBinomial (rate)

private lemma tailZero {m : ℕ} (p : Fin m → ℝ) : poissonBinomialTail p 0 = 1 := by
  rw [poissonBinomialTail, ← sum_poissonBinomialPMF p, Nat.range_succ_eq_Icc_zero]

private lemma tiltedTail {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    poissonBinomialTail p n ≤ exp ((∑ i, p i) * (exp s - 1) - s * n) := by
  have hpos : 0 ≤ exp s - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr hs)
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [tailZero]
    | succ n =>
      rw [poissonBinomialTail, Finset.Icc_eq_empty (by omega : ¬ n + 1 ≤ 0), sum_empty]
      exact (exp_pos _).le
  | succ m ih =>
    cases n with
    | zero =>
      rw [tailZero, Nat.cast_zero, mul_zero, sub_zero, one_le_exp_iff]
      exact mul_nonneg (sum_nonneg fun i _ => (hp i).1) hpos
    | succ n =>
      let q := Fin.tail p
      let a := p 0
      let b := (∑ i, q i) * (exp s - 1) - s * (n + 1 : ℕ)
      have ha : a ∈ Set.Icc (0 : ℝ) 1 := hp 0
      have hq (i : Fin m) : q i ∈ Set.Icc (0 : ℝ) 1 := hp i.succ
      have hn := ih q hq n
      have hn' := ih q hq (n + 1)
      have hrec : poissonBinomialTail p (n + 1) = a * poissonBinomialTail q n +
          (1 - a) * poissonBinomialTail q (n + 1) := by
        conv_lhs => rw [← Fin.cons_self_tail p, poissonBinomialTail_cons_succ]
        change poissonBinomialTail q (n + 1) + a * poissonBinomialPMF q n = _
        rw [poissonBinomialTail_eq_add q n]
        ring
      have he : (∑ i, q i) * (exp s - 1) - s * n = s + b := by
        dsimp [b]; push_cast; ring
      rw [he, exp_add] at hn
      change poissonBinomialTail q (n + 1) ≤ exp b at hn'
      rw [hrec]
      calc _ ≤ a * (exp s * exp b) + (1 - a) * exp b :=
              add_le_add (mul_le_mul_of_nonneg_left hn ha.1)
                (mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr ha.2))
        _ = (a * (exp s - 1) + 1) * exp b := by ring
        _ ≤ exp (a * (exp s - 1)) * exp b :=
              mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
        _ = _ := by
              rw [← exp_add, Fin.sum_univ_succ p]
              congr 1
              change a * (exp s - 1) + ((∑ i, q i) * (exp s - 1) - _) =
                (a + ∑ i, q i) * (exp s - 1) - _
              ring

/-- **Chernoff bound for the Poisson-binomial upper tail.** Let `pᵢ ∈ [0, 1]` and `t ≥ 0`. At
any integer cutoff `n ≥ (1 + t) ∑ pᵢ`, the exact upper tail is at most
`exp (-rate (∑ pᵢ) t)`, where `rate l t = l ((1 + t) log (1 + t) - t)`. The proof tilts by
`log (1 + t)`; it uses neither a Poisson approximation nor an asymptotic regime. -/
theorem poissonBinomialTail_le_exp_neg_rate {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hn : (1 + t) * (∑ i, p i) ≤ n) :
    poissonBinomialTail p n ≤ exp (-rate (∑ i, p i) t) := by
  have hs : 0 ≤ log (1 + t) := log_nonneg (by linarith)
  refine (tiltedTail p hp _ hs n).trans (exp_le_exp.mpr ?_)
  rw [exp_log (by linarith : (0 : ℝ) < 1 + t)]
  calc _ ≤ (∑ i, p i) * (1 + t - 1) - log (1 + t) * ((1 + t) * ∑ i, p i) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hn hs) _
    _ = _ := by unfold rate; ring

end ProbabilityTheory
