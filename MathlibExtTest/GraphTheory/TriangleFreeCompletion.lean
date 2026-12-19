/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TriangleFreeCompletion
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

/-!
# Diameter-two completion tests

The four-vertex path needs one new edge, not the total edge count of the extension.
The empty graph on zero vertices requires none. Triangle-freeness and the distance bound
are tested independently in the concrete example.
-/

namespace MathlibExtTest.GraphTheory.TriangleFreeCompletion

open SimpleGraph MathlibExt.GraphTheory.TriangleFreeDiameterTwoCompletionErdosProblem618Wanted

private abbrev path := pathGraph 4

private def square : SimpleGraph (Fin 4) :=
  SimpleGraph.comap (fun i : Fin 4 ↦ i.val % 2) (⊤ : SimpleGraph ℕ)

private instance : DecidableRel square.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2))

private theorem square_adj (u v : Fin 4) : square.Adj u v ↔ u.val % 2 ≠ v.val % 2 := Iff.rfl

private theorem square_free : square.CliqueFree 3 := by
  classical
  intro s h; obtain ⟨u, v, w, uv, uw, vw, _⟩ := is3Clique_iff.mp h
  simp only [square_adj] at uv uw vw; omega

private theorem square_small : ∀ u v : Fin 4, u ≠ v → square.Adj u v ∨
    ∃ z, square.Adj u z ∧ square.Adj z v := by decide

private theorem path_le : path ≤ square := by
  intro u v h; rw [pathGraph_adj] at h; rw [square_adj]; omega

private theorem one_new : (square \ path).edgeSet.ncard = 1 := by
  have eq : (square \ path).edgeSet = {s(0, 3)} := by
    ext e; induction e using Sym2.inductionOn with
    | _ u v =>
      change (square.Adj u v ∧ ¬ path.Adj u v) ↔ s(u, v) = s(0, 3)
      exact (by decide : ∀ u v : Fin 4, (square.Adj u v ∧ ¬ path.Adj u v) ↔
        s(u, v) = s(0, 3)) u v
  simp [eq]

example : diameterTwoCompletionCost path = 1 := by
  classical
  rw [diameterTwoCompletionCost_eq_sInf]
  let values : Set ℕ := {k | ∃ H : SimpleGraph (Fin 4), path ≤ H ∧ H.CliqueFree 3 ∧
    (∀ u v, u ≠ v → H.Adj u v ∨ ∃ z, H.Adj u z ∧ H.Adj z v) ∧ (H \ path).edgeSet.ncard = k}
  have one : 1 ∈ values := ⟨square, path_le, square_free, square_small, one_new⟩
  have low := Nat.sInf_mem (s := values) ⟨1, one⟩
  change sInf values = 1
  have up := Nat.sInf_le one
  by_contra! ne
  have zero : sInf values = 0 := by omega
  obtain ⟨H, extn, _, diam, size⟩ := low
  rw [zero, edgeSet_sdiff, Set.ncard_eq_zero] at size
  have eq : H = path := le_antisymm (edgeSet_subset_edgeSet.mp (Set.sdiff_eq_empty.mp size)) extn
  subst H
  exact (by decide : ¬ (path.Adj 0 3 ∨ ∃ z, path.Adj 0 z ∧ path.Adj z 3))
    (diam 0 3 (by decide))

example : diameterTwoCompletionCost (⊥ : SimpleGraph (Fin 0)) = 0 := by
  rw [diameterTwoCompletionCost_eq_sInf]
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le (s := {k | ∃ H : SimpleGraph (Fin 0), ⊥ ≤ H ∧ H.CliqueFree 3 ∧
    (∀ x y, x ≠ y → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y) ∧
    (H \ (⊥ : SimpleGraph (Fin 0))).edgeSet.ncard = k})
  exact ⟨⊥, le_rfl, cliqueFree_bot (by decide), fun x ↦ x.elim0, by simp⟩

-- The six-cycle, drawn as K₃,₃ minus a perfect matching. All pairs on one side
-- already have a common neighbor, so *every* admissible completion is K₃,₃.
private def across : SimpleGraph (Fin 6) :=
  SimpleGraph.comap (fun i ↦ i.val % 2) (⊤ : SimpleGraph ℕ)
private def crown := across ⊓ SimpleGraph.comap (fun i : Fin 6 ↦ i.val / 2) (⊤ : SimpleGraph ℕ)
private instance : DecidableRel across.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2))
private instance : DecidableRel crown.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2 ∧ u.val / 2 ≠ v.val / 2))

private theorem forced {H : SimpleGraph (Fin 6)} (le : crown ≤ H) (tri : H.CliqueFree 3)
    (diam : ∀ u v, u ≠ v → H.Adj u v ∨ ∃ z, H.Adj u z ∧ H.Adj z v) : H = across := by
  have cross : H ≤ across := by
    intro u v h; by_contra no
    obtain ⟨z, uz, vz⟩ := (by decide : ∀ u v : Fin 6, u ≠ v → ¬ across.Adj u v →
      ∃ z, crown.Adj u z ∧ crown.Adj v z) u v h.ne no
    exact tri {u, v, z} (is3Clique_triple_iff.mpr ⟨h, le uz, le vz⟩)
  refine le_antisymm cross fun u v adj ↦ ?_
  rcases diam u v adj.ne with h | ⟨z, uz, zv⟩
  · exact h
  · have zu := cross uz; have vz := cross zv
    change u.val % 2 ≠ v.val % 2 at adj
    change u.val % 2 ≠ z.val % 2 at zu
    change z.val % 2 ≠ v.val % 2 at vz
    omega

private theorem across_free : across.CliqueFree 3 := by
  intro s h; obtain ⟨u, v, w, uv, uw, vw, _⟩ := is3Clique_iff.mp h
  change u.val % 2 ≠ v.val % 2 at uv; change u.val % 2 ≠ w.val % 2 at uw
  change v.val % 2 ≠ w.val % 2 at vw; omega

example : diameterTwoCompletionCost crown = 3 := by
  classical
  rw [diameterTwoCompletionCost_eq_sInf]
  let Vals : Set ℕ := {k | ∃ H : SimpleGraph (Fin 6), crown ≤ H ∧ H.CliqueFree 3 ∧
    (∀ x y, x ≠ y → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y) ∧ (H \ crown).edgeSet.ncard = k}
  have missing : (across \ crown).edgeSet = {s(0, 1), s(2, 3), s(4, 5)} := by
    ext e; induction e using Sym2.inductionOn with
    | _ u v =>
      exact (by decide : ∀ u v : Fin 6, (across.Adj u v ∧ ¬ crown.Adj u v) ↔
        s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(4, 5)) u v
  have count : (across \ crown).edgeSet.ncard = 3 := by
    rw [missing]; simp
  have three : 3 ∈ Vals := ⟨across, inf_le_left, across_free,
    by decide, count⟩
  obtain ⟨H, le, tri, diam, size⟩ := Nat.sInf_mem (s := Vals) ⟨3, three⟩
  rw [forced le tri diam, count] at size; exact size.symm

end MathlibExtTest.GraphTheory.TriangleFreeCompletion
