/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Pairwise Borda margins after other candidates withdraw -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BordaWithdrawal

open Finset

/-- **Borda points against a retained field.** A ballot gives one point for every retained
rival ranked strictly below a candidate, with smaller natural ranks preferred. A second
finalist always remains; the other retained candidates form a finite set $S$. Sum these
points with real voter weights. For strict rankings and nonnegative weights, this uses the
usual Borda convention shifted by a constant common to every candidate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, identifies the Borda ordering with
aggregated pairwise votes. This restricted-field score convention is defined here. -/
def score {V I : Type*} [Fintype V] (w : V → ℝ) (a b : V → ℕ) (r : V → I → ℕ) (S : Finset I) :=
  ∑ v, w v * ((if a v < b v then 1 else 0) + (∑ i ∈ S, if a v < r v i then 1 else 0))

/-- **Withdrawal contributions add independently.** Fix two finalists and a collection of
other candidates. For finitely many weighted voters and any retained subset $S$, the finalists'
difference in weighted Borda
points equals their direct head-to-head margin plus a sum over $S$. Candidate $i$ contributes
the weight ranking the first finalist above $i$ minus the weight ranking the second above it.
Thus a withdrawal changes the pair's margin by its own contribution regardless of other
withdrawals. The identity also holds algebraically for arbitrary real weights and rank ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, states the pairwise-vote
representation. This exact margin for a restricted candidate field is proved here. -/
theorem additive {V I : Type*} [Fintype V] (w : V → ℝ) (a b : V → ℕ) (r : V → I → ℕ)
    (S : Finset I) :
    let m := score w a b r ∅-score w b a r ∅
    score w a b r S - score w b a r S = m+∑ i ∈ S,
      ∑ v, w v * ((if a v < r v i then 1 else 0) - (if b v < r v i then 1 else 0)) := by
  intro m
  have split (a b : V → ℕ) : score w a b r S = score w a b r ∅ +
      ∑ i ∈ S,∑ v, w v * (if a v < r v i then 1 else 0) := by
    unfold score; simp only [sum_empty, add_zero, mul_add, mul_sum, sum_add_distrib]; rw [sum_comm]
  rw [split a b, split b a]; simp_rw [mul_sub, sum_sub_distrib]; dsimp [m]; ring

private theorem lowest {I : Type*} [Fintype I] (d : I → ℝ) (S : Finset I) :
    (∑ i, min 0 (d i)) ≤ ∑ i ∈ S, d i := by
  classical
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun i => i ∈ S) (f := fun i => min 0 (d i))]
  simp only [filter_mem_eq_inter, univ_inter]; have le := sum_le_sum (s := S)
    (fun i _ => min_le_right 0 (d i)); have nn := sum_nonpos (s := {i ∈ univ | i ∉ S})
    (fun i _ => min_le_left 0 (d i)); linarith

/-- **Worst margin and withdrawal-proof strict preference.** For finitely many voters and
other candidates, the minimum Borda margin over all choices of remaining opponents is the
direct margin plus the sum of all negative contributions. Retaining just those adverse
opponents attains the minimum. The first finalist strictly beats the second in every field
if and only if this minimum is positive; keeping or removing a neutral opponent has no effect.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 222, gives the Borda point rule.
The extremum over withdrawals and the sharp robustness criterion are proved here. -/
theorem worst {V I : Type*} [Fintype V] [Fintype I] (w : V → ℝ) (a b : V → ℕ) (r : V → I → ℕ) :
    let d := fun i => ∑ v, w v * ((if a v < r v i then 1 else 0) - (if b v < r v i then 1 else 0))
    let M := fun S => score w a b r S - score w b a r S
    let L := M ∅+∑ i, min 0 (d i)
    IsLeast (Set.range M) L ∧ M (univ.filter fun i => d i < 0) = L ∧
      ((∀ S, 0 < M S) ↔ 0 < L) := by
  classical
  intro d M L; have form (S : Finset I) : M S = M ∅+∑ i ∈ S, d i := additive ..
  have att : M (univ.filter fun i => d i < 0) = L := by
    rw [form, sum_filter]; dsimp only [L]; congr 1; apply sum_congr rfl
    intro i _; by_cases h : d i < 0 <;> simp [h, min_def]
  refine ⟨⟨⟨_, att⟩, ?_⟩, att, ?_⟩
  · rintro _ ⟨S, rfl⟩; rw [form]; exact add_le_add_right (lowest d S) _
  · constructor
    · intro h; rw [← att]; exact h _
    · intro h S; rw [form]; exact h.trans_le (add_le_add_right (lowest d S) _)

end MathlibExt.GameTheory.BordaWithdrawal
