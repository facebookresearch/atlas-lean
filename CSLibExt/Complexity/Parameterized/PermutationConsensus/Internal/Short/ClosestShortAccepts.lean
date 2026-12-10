/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortSolver
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSwapCorrect

/-! # Closest Short Accepts -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

open Equiv Equiv.Perm

lemma solve_iff_accepts_of_rows {x : List ℕ} {xs : List (List ℕ)} {d : ℕ}
    {first : Perm (Fin x.length)} {rest : List (Perm (Fin x.length))}
    (h : wellFormed (x :: xs) = true) (hw : (first :: rest).map permWord = x :: xs) :
    solve first rest d = true ↔ accepts (.moves .shortBlock) .closest none (x :: xs, d) = true := by
  rw [solve_correct, accepts_closest_iff_center .shortBlock d h]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun y hy => ?_⟩
    rw [← hw] at hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact hp q hq
  · rintro ⟨p, hp⟩
    refine ⟨p, fun q hq => hp (permWord q) ?_⟩
    rw [← hw]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩

private lemma exists_word_list {n : ℕ} (xs : List (List ℕ))
    (h : ∀ y ∈ xs, y.Perm (List.range' 1 n)) :
    ∃ ps : List (Perm (Fin n)), ps.map permWord = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨p, hp⟩ := exists_permWord (h y List.mem_cons_self)
    obtain ⟨ps, hps⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨p :: ps, by simp only [List.map_cons, hp, hps]⟩

/- All canonical valid nonempty row families admit a positional representation, and its solver
agrees with the pinned list acceptance predicate. -/
lemma exists_canonical_short_solver (x : List ℕ) (xs : List (List ℕ)) (d : ℕ)
    (h : wellFormed (x :: xs) = true) :
    ∃ (first : Perm (Fin x.length)) (rest : List (Perm (Fin x.length))),
      (first :: rest).map permWord = x :: xs ∧
        (solve first rest d = true ↔ accepts (.moves .shortBlock) .closest none (x :: xs, d) =
          true) := by
  have hw : ∀ y ∈ x :: xs, y.Perm (List.range' 1 x.length) := by
    simpa only [wellFormed, List.all_eq_true, decide_eq_true_eq] using h
  obtain ⟨p, hp⟩ := exists_permWord (hw x List.mem_cons_self)
  obtain ⟨ps, hps⟩ := exists_word_list xs (fun y hy => hw y (List.mem_cons_of_mem _ hy))
  have hr : (p :: ps).map permWord = x :: xs := by simp only [List.map_cons, hp, hps]
  exact ⟨p, ps, hr, solve_iff_accepts_of_rows h hr⟩

@[simp] lemma accepts_short_nil (d : ℕ) :
    accepts (.moves .shortBlock) .closest none ([], d) = false := rfl

end Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
