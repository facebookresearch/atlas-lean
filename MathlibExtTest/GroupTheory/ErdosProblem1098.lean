/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.ErdosProblem1098
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Tests for the uniform clique bound

The infinite noncommutative group `S₃ × ℤ` has only finite non-commuting cliques.
Applying the uniform clique bound to this group gives a bound at least three,
as witnessed by the three transpositions in `S₃`.
-/

namespace MathlibExtTest.GroupTheory.ErdosProblem1098

open MathlibExt.GroupTheory.ErdosProblem1098Wanted

private abbrev TestGroup := Equiv.Perm (Fin 3) × Multiplicative ℤ

private theorem finite_cliques (s : Set TestGroup)
    (hs : (nonCommutingGraph TestGroup).IsClique s) : s.Finite := by
  apply Set.Finite.of_injOn (f := Prod.fst) (t := Set.univ) (fun _ _ => Set.mem_univ _) _
    Set.finite_univ
  intro x hx y hy hxy
  by_contra hne
  apply hs hx hy hne
  change x * y = y * x
  apply Prod.ext
  · simp only [Prod.fst_mul, hxy]
  · exact mul_comm _ _

example : Infinite TestGroup := inferInstance

example : ∃ n : ℕ, 3 ≤ n ∧ ∀ s : Finset TestGroup,
    (nonCommutingGraph TestGroup).IsClique (s : Set TestGroup) → s.card ≤ n := by
  obtain ⟨n, hn⟩ := uniformCliqueBound_holds TestGroup finite_cliques
  let : DecidableRel (nonCommutingGraph TestGroup).Adj :=
    fun x y => inferInstanceAs (Decidable (x * y ≠ y * x))
  let s : Finset TestGroup :=
    {⟨Equiv.swap 0 1, Multiplicative.ofAdd 5⟩,
      ⟨Equiv.swap 1 2, Multiplicative.ofAdd 7⟩,
      ⟨Equiv.swap 0 2, Multiplicative.ofAdd 11⟩}
  have hc : (nonCommutingGraph TestGroup).IsClique (s : Set TestGroup) := by decide
  refine ⟨n, ?_, hn⟩
  have hcard : s.card = 3 := by decide
  simpa only [hcard] using hn s hc

end MathlibExtTest.GroupTheory.ErdosProblem1098
