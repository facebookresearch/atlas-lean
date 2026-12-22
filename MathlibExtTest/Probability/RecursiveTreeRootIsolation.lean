/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RecursiveTreeRootIsolation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Isolating the root on five vertices -/

open Finset Function Equiv
open MathlibExt.Probability.RecursiveTreeRootIsolation
namespace MathlibExtTest.RecursiveTreeRootIsolation

-- The parents of 0 and 1 are both 0; the last three parents are the independent choices.
private abbrev T := Fin 2 × Fin 3 × Fin 4
private abbrev O := Perm (Fin 4)
private def par (t : T) (x : ℕ) := match x with
  | 2 => t.1.val
  | 3 => t.2.1.val
  | 4 => t.2.2.val
  | _ => 0

private def below (t : T) (a x : ℕ) := ∃ j : Fin 5, (par t)^[j.val] x = a
private instance decidableBelow (t : T) (a x : ℕ) : Decidable (below t a x) := by
  unfold below; infer_instance
private def order (p : O) := (List.ofFn (fun i : Fin 4 ↦ (p i).val + 1))

-- The priority list is independent of the tree. At every step check current membership,
-- skip a discarded edge, and charge only the newly discarded vertices for an executed cut.
private def run (t : T) (s : Finset ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => if a ∈ s then
      let d := s.filter (below t a)
      d.card :: run t (s \ d) l
    else run t s l

private def first (j : ℕ) := (univ.filter fun t : T × Fin 4 ↦
  ((range 5).filter (below t.1 (t.2.val + 1))).card = j).card
private def cuts (k : ℕ) := (univ.filter fun t : T × O ↦
  (run t.1 (range 5) (order t.2)).length = k).card

example : Fintype.card (T × Fin 4) = 96 := by decide
example : (first 1, first 2, first 3, first 4) = (60, 20, 10, 6) := by decide +kernel
example : Fintype.card (T × O) = 576 := by rw [Fintype.card_prod, Fintype.card_perm]; decide
example : (cuts 1, cuts 2, cuts 3, cuts 4) = (36, 130, 230, 180) := by decide +kernel

-- Cutting the first edge of a path skips all its descendants' priorities; in a star
-- exactly one vertex is removed at every cut.
example : run (1, 2, 3) (range 5) (order (Equiv.refl _)) = [4] := by decide +kernel
example : run (0, 0, 0) (range 5) (order (Equiv.refl _)) = [1, 1, 1, 1] := by decide +kernel

-- Independent of the priority census: expand the transition PGF for the actual root-cut law.
example (z : ℝ) : countPGF 5 z = (36 * z + 130 * z ^ 2 + 230 * z ^ 3 + 180 * z ^ 4) / 576 := by
  have a := pgf_succ 0 z; norm_num [sum_range_succ, pgf_one] at a
  have b := pgf_succ 1 z; norm_num [sum_range_succ, pgf_one, a] at b
  have c := pgf_succ 2 z; norm_num [sum_range_succ, pgf_one, a, b] at c
  have d := pgf_succ 3 z; norm_num [sum_range_succ, pgf_one, a, b, c] at d
  rw [d]; ring

example : law (range 5) (fun l ↦ if l.head? = some 3 then 1 else 0) = 10 / 96 := by
  rw [first_drop (range 5) (by decide) (by decide)]; norm_num

-- A nonempty subset is not necessarily a possible detached set: it cannot contain 0 here.
example (t : MathlibExt.Probability.RecursiveTreeRootIsolation.Tree (range 3))
    (a : children (range 3)) : 0 ∉ branch t a.val := by
  let root : ↥(range 3) := ⟨0, by decide⟩
  obtain ⟨r, _, hr, _, retained, _⟩ := cut_components t a root
  have same : r = root := Subtype.ext (hr.trans (Nat.eq_zero_of_le_zero (min'_le _ 0 root.2)))
  rw [same] at retained
  exact retained.mp (.refl _)

end MathlibExtTest.RecursiveTreeRootIsolation
