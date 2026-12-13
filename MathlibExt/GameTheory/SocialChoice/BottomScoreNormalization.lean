/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic

/-! # Repeated crossing under ballot-by-ballot range normalization -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BottomScoreNormalization

/-- **Normalized lead over weighted two-candidate ballots after adding a last name.**
A ballot type $(m,s)$ puts its favorite at $m>0$ and the other candidate at zero.
Its mass is $|s|$; the sign chooses which of the two is favored. A common dummy gets
score $-x$, strictly below both. Rescaling each ballot to minimum zero and maximum
one gives this difference between the two original candidates' total scores.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, treats a rule as
an aggregator. The ballot normalization and common bottom score are defined here. -/
def lead (L : List (ℝ × ℝ)) (x : ℝ) := (L.map (fun v => v.2 * v.1 / (x + v.1))).sum

/-- **A common last-place score can induce any prescribed finite crossing pattern.**
For a list of positive thresholds there is one fixed weighted electorate whose lead
has the sign of the product of the threshold differences at every positive $x$.
The normalization factor is strictly positive. Distinct thresholds therefore yield
successive strict reversals, with no extra tie. Neither old grade changes on any
ballot and the dummy remains last throughout. The positive grade levels can all be
chosen at most one greater than the length of the list.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
rules. The finite realization by normalized ballots is constructed here. -/
theorem realize (T : List ℝ) (pos : ∀ t ∈ T, 0 < t) :
    ∃ L : List (ℝ × ℝ), (∀ v ∈ L, 0<v.1 ∧ v.1≤T.length + 1) ∧
      ∀ x>0,∃ z>0, z * lead L x=(T.map (fun t => x - t)).prod := by
  induction T with
  | nil =>
    refine ⟨[(1, 1)], ?_, ?_⟩
    · simp
    · intro x xp; refine ⟨x + 1, by linarith, ?_⟩; simp [lead, show x + 1≠0 by linarith]
  | cons t T ih =>
    obtain ⟨L, hl, repr⟩ := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))
    let B : ℝ := T.length + 2
    have bp : 0<B := by dsimp [B]; positivity
    let split := fun (v : ℝ × ℝ) => [(v.1,-v.2 * (v.1 + t) / (B - v.1)),
      (B, v.2 * v.1 * (B + t) / (B * (B - v.1)))]
    have safe v (hv : v ∈ L) : 0<B - v.1 := by have h := (hl v hv).2; dsimp [B]; linarith
    have one v (hv : v ∈ L) x (xp : 0<x) : lead (split v) x=
        (v.2 * v.1 / (x + v.1)) * ((x - t) / (x + B)) := by
      have nz := (safe v hv).ne'; have ax := (add_pos xp (hl v hv).1).ne'
      have bx := (add_pos xp bp).ne'; simp only [split, lead, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]; field_simp; ring
    have flat (K : List (ℝ × ℝ)) (sub : ∀ v ∈ K, v ∈ L) x (xp : 0<x) :
        lead (K.flatMap split) x=lead K x * ((x - t) / (x + B)) := by
      induction K with
      | nil => simp [lead]
      | cons v K rec =>
        have a := one v (sub v (by simp)) x xp
        have b := rec (fun u hu => sub u (List.mem_cons_of_mem _ hu))
        simp only [List.flatMap_cons, lead, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons] at a b ⊢; linarith only [a, b]
    refine ⟨L.flatMap split, ?_, ?_⟩
    · intro v h; obtain ⟨q, hq, hv⟩ := List.mem_flatMap.mp h
      simp only [split, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl|rfl
      · have a := hl q hq; simp only [List.length_cons, Nat.cast_succ]
        exact ⟨a.1, by linarith only [a.2]⟩
      · exact ⟨bp, by simp [B]; linarith⟩
    · intro x xp; obtain ⟨z, zp, eq⟩ := repr x xp
      refine ⟨z * (x + B), mul_pos zp (add_pos xp bp), ?_⟩
      rw [flat L (fun _ h => h) x xp, List.map_cons, List.prod_cons,← eq]
      field_simp [(add_pos xp bp).ne']

end MathlibExt.GameTheory.BottomScoreNormalization
