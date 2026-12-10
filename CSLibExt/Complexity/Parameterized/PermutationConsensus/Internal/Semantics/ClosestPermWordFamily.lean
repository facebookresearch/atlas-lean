/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSwapSolver

/-! # Closest Perm Word Family -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv

/- Represent a list of canonical rows by positional permutations of the same degree. -/
lemma exists_permWord_list {n : ℕ} (xs : List (List ℕ))
    (h : ∀ y ∈ xs, y.Perm (List.range' 1 n)) :
    ∃ ps : List (Perm (Fin n)), ps.map permWord = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨p, hp⟩ := exists_permWord (h y List.mem_cons_self)
    obtain ⟨ps, hps⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨p :: ps, by simp only [List.map_cons, hp, hps]⟩

/- A well-formed nonempty family admits a positional representation at the first row's degree. -/
lemma exists_permWord_family (x : List ℕ) (xs : List (List ℕ))
    (h : wellFormed (x :: xs) = true) :
    ∃ (p : Perm (Fin x.length)) (qs : List (Perm (Fin x.length))),
      (p :: qs).map permWord = x :: xs := by
  have hw : ∀ y ∈ x :: xs, y.Perm (List.range' 1 x.length) := by
    simpa only [wellFormed, List.all_eq_true, decide_eq_true_eq] using h
  obtain ⟨p, hp⟩ := exists_permWord (hw x List.mem_cons_self)
  obtain ⟨qs, hqs⟩ := exists_permWord_list xs (fun y hy => hw y (List.mem_cons_of_mem _ hy))
  exact ⟨p, qs, by simp only [List.map_cons, hp, hqs]⟩

private lemma permWord_finCongr {n m : ℕ} (h : n = m) (p : Perm (Fin n)) :
    permWord ((finCongr h).permCongr p) = permWord p := by
  subst m
  rfl

/- On positional inputs the source acceptor quantifies over positional centers of the original
common degree, without an exposed cast from the first row's length. -/
lemma accepts_permWord_family_iff {n : ℕ} (m : Move) (d : ℕ)
    (p : Perm (Fin n)) (qs : List (Perm (Fin n))) :
    accepts (.moves m) .closest none ((p :: qs).map permWord, d) = true ↔
      ∃ c : Perm (Fin n), ∀ q ∈ p :: qs, within (.moves m) (permWord c) (permWord q) d = true := by
  rw [List.map_cons, accepts_closest_iff_center m d (wellFormed_permWords p qs)]
  let e := (finCongr (length_permWord p)).permCongr
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e c, fun q hq => ?_⟩
    rw [show permWord (e c) = permWord c from permWord_finCongr (length_permWord p) c]
    exact hc _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  · rintro ⟨c, hc⟩
    refine ⟨e.symm c, fun y hy => ?_⟩
    have he : permWord (e.symm c) = permWord c := by
      rw [← permWord_finCongr (length_permWord p) (e.symm c)]
      exact congrArg permWord (e.apply_symm_apply c)
    rw [he]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (show y ∈ (p :: qs).map permWord from hy)
    exact hc q hq

end Cslib.Complexity.PermutationConsensus.ClosestSearch
