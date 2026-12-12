/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxCut
public import MathlibExt.Probability.Combinatorics.FairRandomSubset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# The probability of cutting at least half the edges

A cut is represented by its Boolean vertex labels. The event `m ≤ 2 * cutCount G x`
includes ties when `m` is even and requires at least `⌈m / 2⌉` cut edges when `m` is odd.

Source: The single-cut and independent-trial bounds are proved here for uniform Boolean vertex
labels, using the sum of the cut sizes over all labelings and the product law for repeated cuts.
-/

public section

namespace Cslib.Algorithms.Lean.MaxCut

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.Combinatorics.RandomSubset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **A fair random cut reaches half the edges.** In a finite simple graph with $m\ge 1$ edges,
label each vertex independently with a fair bit. The probability that at least half of the
edges have differently labeled endpoints is at least $1/(2m)$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, version of 6 Dec 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The probability bound is proved here:
the expected cut has size $m/2$, a failed cut has twice its size at most $m-1$, and no cut
has more than $m$ edges. Summing these inequalities gives success probability at least $1/(2m)$. -/
theorem le_measureReal_fairLaw_half_le_cutCount (hm : 0 < G.edgeFinset.card) :
    1 / (2 * (G.edgeFinset.card : ℝ)) ≤
      (fairLaw V).real {x | G.edgeFinset.card ≤ 2 * cutCount G x} := by
  classical
  let m := G.edgeFinset.card
  let good := univ.filter fun x => m ≤ 2 * cutCount G x
  -- A failure has `2 * cutCount + 1 ≤ m`; a success can cut at most `m` edges.
  have hpoint (x : V → Bool) : 2 * cutCount G x + 1 ≤ m + (if x ∈ good then 2 * m else 0) := by
    have hcap : cutCount G x ≤ m := card_filter_le ..
    have hm' : 0 < m := hm
    simp only [good, mem_filter, mem_univ, true_and]
    split <;> omega
  have hsum := sum_le_sum (s := univ) fun x _ => hpoint x
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, sum_ite_mem, univ_inter,
    nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool] at hsum
  have hmean : 2 ^ Fintype.card V * m ≤ 2 * ∑ x, cutCount G x := by
    rw [sum_cutCount, ← mul_assoc]
    apply Nat.mul_le_mul_right
    cases n : Fintype.card V <;> simp [pow_succ, Nat.mul_comm]
  have hcount : 2 ^ Fintype.card V ≤ good.card * (2 * m) := by
    rw [Nat.mul_left_comm good.card 2 m]
    exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hmean _).trans hsum)
  have hevent : {x | G.edgeFinset.card ≤ 2 * cutCount G x} = (good : Set (V → Bool)) := by
    ext x
    simp [good, m]
  rw [hevent, measureReal_def, fairLaw_eq_uniformOn, uniformOn_univ, Measure.count_apply_finset,
    Fintype.card_fun, Fintype.card_bool]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  exact_mod_cast hcount

/-- **Independent fair cuts amplify success.** In a finite simple graph with $m\ge 1$ edges,
draw $2mk$ independent cuts, each using independent fair vertex labels. For every natural $k$,
the probability that at least one of the cuts crosses at least half the edges is at least
$1-2^{-k}$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, version of 6 Dec 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The $2mk$-trial bound is proved here:
independence makes the probability of missing on every cut the product of the miss probabilities.
Each block of $2m$ cuts misses with probability at most $e^{-1}<1/2$. For $k=0$ the stated
lower bound is zero. No running-time bound is asserted. -/
theorem le_measureReal_fairRuns_exists_half_le_cutCount (hm : 0 < G.edgeFinset.card) (k : ℕ) :
    1 - (1 / 2 : ℝ) ^ k ≤ (Measure.pi fun _ : Fin (2 * G.edgeFinset.card * k) => fairLaw V).real
      {ω | ∃ i, G.edgeFinset.card ≤ 2 * cutCount G (ω i)} := by
  let b := 2 * G.edgeFinset.card
  let S : Set (V → Bool) := {x | G.edgeFinset.card ≤ 2 * cutCount G x}
  let miss := Set.univ.pi (fun _ : Fin (b * k) => Sᶜ)
  have hsuccess : {ω | ∃ i, G.edgeFinset.card ≤ 2 * cutCount G (ω i)} = missᶜ := by
    ext ω
    simp [miss, Set.mem_pi, S]
  rw [hsuccess, probReal_compl_eq_one_sub (MeasurableSet.of_discrete (s := miss))]
  apply sub_le_sub_left
  have hprod : (Measure.pi fun _ : Fin (b * k) => fairLaw V).real miss =
      ((fairLaw V).real Sᶜ) ^ (b * k) := by
    simp [miss, measureReal_def, Measure.pi_pi]
  rw [hprod, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have hsingle : 1 / (b : ℝ) ≤ (fairLaw V).real S := by
    simpa [b, S] using le_measureReal_fairLaw_half_le_cutCount G hm
  have hmiss : (fairLaw V).real Sᶜ ≤ 1 - 1 / (b : ℝ) := by
    rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete (s := S))]
    linarith
  have hb : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by dsimp [b]; omega)
  exact (pow_le_pow_left₀ measureReal_nonneg hmiss b).trans
    ((Real.one_sub_div_pow_le_exp_neg hb).trans Real.exp_neg_one_lt_half.le)

end Cslib.Algorithms.Lean.MaxCut
