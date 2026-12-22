/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.TournamentOddSquareDeterminants
import Mathlib.Tactic.FinCases

/-!
# A bordered transitive tournament with Seidel determinant 49

The last four vertices are transitive. The first border has alternating signs. Reversing
one arc on the second border, without changing any arc between old vertices, changes the
determinant from 49 to 25.
-/

open Matrix MathlibExt.GraphTheory.TournamentScoreSequenceWanted
namespace TournamentSeidel.Examples

private def data6 : Array ℤ := #[
    0, 1, 1, -1, 1, -1,
    -1, 0, -1, 1, -1, -1,
    -1, 1, 0, 1, 1, 1,
    1, -1, -1, 0, 1, 1,
    -1, 1, -1, -1, 0, 1,
    1, 1, -1, -1, -1, 0]
private def flipped : Array ℤ := (data6.set! 9 (-1)).set! 19 1
private def S : Matrix (Fin 6) (Fin 6) ℤ := fun i j ↦ data6.getD (6 * i.val + j.val) 0
private def S' : Matrix (Fin 6) (Fin 6) ℤ := fun i j ↦ flipped.getD (6 * i.val + j.val) 0
private def arc (M : Matrix (Fin 6) (Fin 6) ℤ) (i j : Fin 6) := M i j == 1
private def seidelOf {n : ℕ} (T : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ if i = j then 0 else if T i j then 1 else -1
private lemma correct : seidelOf (arc S) = S ∧ seidelOf (arc S') = S' := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
private lemma tournaments : IsTournament (arc S) ∧ IsTournament (arc S') := by decide +kernel
private def expand : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, M => ∑ j : Fin (n + 1),
      (-1 : ℤ) ^ j.val * M 0 j * expand n (M.submatrix Fin.succ j.succAbove)

private lemma det_expand {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : M.det = expand n M := by
  induction n with
  | zero => exact Matrix.det_isEmpty
  | succ n ih => rw [Matrix.det_succ_row_zero, expand]; simp only [ih]

private lemma det6 : (seidelOf (arc S)).det = 49 := by
  rw [correct.1, det_expand]; decide +kernel
private lemma det6' : (seidelOf (arc S')).det = 25 := by
  rw [correct.2, det_expand]; decide +kernel

-- Explicit arc checks for the transitive core and for the reversed arc between 1 and 3.
example : (∀ i j : Fin 4, arc S (i.natAdd 2) (j.natAdd 2) = decide (i < j)) ∧
    arc S 1 3 = true ∧ arc S' 3 1 = true := by decide

-- The general theorem also gives a transitive six-vertex core at k = 17 on eight vertices.
example : ∃ T : Fin 8 → Fin 8 → Bool, IsTournament T ∧ (seidelOf T).det = 289 ∧
    ∃ f : Fin 6 ↪ Fin 8, ∀ i j l,
      T (f i) (f j) = true → T (f j) (f l) = true → T (f i) (f l) = true := by
  obtain ⟨T, hT, hdet, f, hf⟩ := exists_tournament_det_square 6 17 ⟨3, rfl⟩ ⟨8, rfl⟩ (by decide)
  exact ⟨T, hT, hdet, f, hf⟩

end TournamentSeidel.Examples
