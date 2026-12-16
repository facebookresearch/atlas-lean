/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FictitiousPlay.SteadyState
public import MathlibExt.GameTheory.LemkeHowson
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Attained steady states of fictitious play -/

public section

namespace MathlibExt.GameTheory.FictitiousPlay

open Convexity LemkeHowsonWanted

variable {I J : Type*} [Fintype I] [Fintype J]

-- After t, each score difference is affine in the number of further observations of b.
omit [Fintype I] in
private theorem best_of_constant_tail (u : I → J → ℝ) (p : StdSimplex ℝ J) (mass : ℝ)
    (obs : ℕ → J) (t : ℕ) (a : I) (b : J) (hobs : ∀ n, obs (t + n) = b)
    (hbest : ∀ n k, score u p mass obs (t + n) k ≤ score u p mass obs (t + n) a) (k : I) :
    u k b ≤ u a b := by
  have hs (n : ℕ) (i : I) : score u p mass obs (t + n) i =
      score u p mass obs t i + n * u i b := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.add_succ, score_succ, ih, hobs]; push_cast; ring
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((score u p mass obs t a - score u p mass obs t k) /
    (u k b - u a b))
  have hex := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have bound := hbest n k
  rw [hs, hs] at bound
  linarith only [hex, bound]

/-- **An attained pure steady state is a Nash equilibrium.** In finite two-player fictitious
play with positive prior counts, suppose that whenever $(i,j)$ is played it recurs at the next
round. If a run actually plays $(i,j)$, neither player can improve the stage payoff by a
unilateral deviation from this pair. The occurrence hypothesis distinguishes an absorbing state
of play from a pair which no run can ever visit.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent
Systems*](https://www.masfoundations.org/download.html), authors’ revision 1.1 (2010),
Definition 7.2.1 and Theorem 7.2.3, with occurrence explicit. -/
theorem isBimatrixNash_of_absorbing_of_played {A B : I → J → ℝ} {i : I} {j : J}
    (h : Absorbing A B i j) (s : Run A B) (t : ℕ) (hi : s.row t = i) (hj : s.col t = j) :
    IsBimatrixNash A B (StdSimplex.single i) (StdSimplex.single j) := by
  classical
  have tail (n : ℕ) : s.row (t + n) = i ∧ s.col (t + n) = j := by
    induction n with
    | zero => exact ⟨hi, hj⟩
    | succ n ih => exact h s (t + n) ih.1 ih.2
  have row := best_of_constant_tail A s.priorRow s.massRow s.col t i j (fun n => (tail n).2)
    (fun n k => (tail n).1 ▸ s.row_best (t + n) k)
  have col := best_of_constant_tail (Function.swap B) s.priorCol s.massCol s.row t j i
    (fun n => (tail n).1) (fun n k => (tail n).2 ▸ s.col_best (t + n) k)
  apply (isBimatrixNash_iff_forall_pure_deviation_le ..).2
  simpa [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply, ite_mul, mul_ite,
    Function.swap] using And.intro row col

end MathlibExt.GameTheory.FictitiousPlay
