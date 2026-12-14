/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.FolkmanChromaticBound
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Folkman's bound is not an odd-cycle deletion bound

Take a six-cycle and join its three even vertices in a triangle, as in Figure 1 of
Bonamy et al. It satisfies the hypothesis for `k = 1`, yet deleting any one vertex still
leaves a triangle. In particular a coloring argument cannot simply delete one exception.
-/

namespace MathlibExtTest.Folkman
open MathlibExt.GraphTheory.IndependentSetsChromaticBoundErdosProblem922Wanted

private def graph : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun i j =>
  (i.val + 1) % 6 = j.val ∨ i.val % 2 = 0 ∧ j.val % 2 = 0

private instance : DecidableRel graph.Adj := fun i j => inferInstanceAs (Decidable
  (i ≠ j ∧ (((i.val + 1) % 6 = j.val ∨ i.val % 2 = 0 ∧ j.val % 2 = 0) ∨
    ((j.val + 1) % 6 = i.val ∨ j.val % 2 = 0 ∧ i.val % 2 = 0))))

example : graph.Colorable 3 := by
  apply chromaticBoundFromIndependentSets_holds 1
  have h : ∀ S : Finset (Fin 6), ∃ I ∈ S.powerset,
      (∀ i ∈ I, ∀ j ∈ I, ¬ graph.Adj i j) ∧ S.card ≤ 2 * I.card + 1 := by decide +kernel
  intro S; obtain ⟨I, sub, stable, size⟩ := h S
  exact ⟨I, Finset.mem_powerset.mp sub, (fun _ hi _ hj _ => stable _ hi _ hj), by omega⟩

example (v : Fin 6) : ¬ (graph.induce {x | x ≠ v}).Colorable 2 := by
  have h : ∀ x : Fin 6, ∃ t : Fin 3 → Fin 6,
      (∀ i, t i ≠ x) ∧ ∀ i j, i ≠ j → graph.Adj (t i) (t j) := by decide +kernel
  obtain ⟨t, avoid, triangle⟩ := h v
  rintro ⟨color⟩
  let f (i : Fin 3) := color ⟨t i, avoid i⟩
  have inj : Function.Injective f := by
    intro i j eqn; by_contra ne
    exact color.valid (v := ⟨t i, avoid i⟩) (w := ⟨t j, avoid j⟩) (triangle i j ne) eqn
  have := Fintype.card_le_of_injective f inj; simp at this

-- The majority hypothesis in Hajnal's step is strict: on a single edge, maximum
-- independent sets have half the vertices, but neither endpoint belongs to both.
example :
    let K : SimpleGraph (Fin 2) := ⊤
    K.indepNum = 1 ∧ ∀ v : Fin 2, ∃ I : Finset (Fin 2),
      K.IsIndepSet (I : Set (Fin 2)) ∧ I.card = K.indepNum ∧ v ∉ I := by
  intro K
  have one : K.indepNum = 1 := by
    obtain ⟨I, hI⟩ := K.exists_isNIndepSet_indepNum
    have small : I.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      by_contra ne; exact hI.isIndepSet ha hb ne ne
    have single : K.IsIndepSet (↑({0} : Finset (Fin 2)) : Set (Fin 2)) := by decide
    have lower := single.card_le_indepNum
    rw [Finset.card_singleton] at lower
    exact le_antisymm (hI.card_eq ▸ small) lower
  rw [one]; exact ⟨rfl, by decide⟩

end MathlibExtTest.Folkman
