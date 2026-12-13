/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FactorCriticalOddEars
import MathlibExt.Combinatorics.SimpleGraph.EarDecomposition

open SimpleGraph SimpleGraph.OddEars Finset MathlibExt.Combinatorics.Matching.GallaiEdmonds

-- Two triangles meeting at vertex 0: there is no 2-connectivity assumption.
private abbrev side (v : Fin 5) := v.val ≤ 2
private abbrev rel (u v : Fin 5) := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (side u ↔ side v))
private def bow : SimpleGraph (Fin 5) where
  Adj := rel
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
private instance : DecidableRel bow.Adj := fun u v => inferInstanceAs (Decidable (rel u v))
private def twoTriangles : List (Ear (Fin 5)) := [(0, [1, 2], 0), (0, [3, 4], 0)]
private theorem both : replay bow {0} ∅ twoTriangles = true := by decide +kernel
private theorem critical : IsFactorCritical bow := (lovasz_iff bow 0).mpr ⟨_, both⟩
example (v : Fin 5) : ∃ M : (bow.induce ({v}ᶜ : Set (Fin 5))).Subgraph, M.IsPerfectMatching :=
  critical v
example (r : Fin 5) : HasDecomposition bow r := (lovasz_iff bow r).mp critical
example : replay bow {1} ∅ [(1, [2, 0], 1), (0, [3, 4], 0)] = true := by decide +kernel
example : (search bow twoTriangles 2 {0} ∅).isSome = true := by decide +kernel

-- Not just these chosen ears: after the first triangle ANY ear introducing a vertex
-- must have both ends at 0. The open-ear theorem for 2-connected graphs cannot do this.
example {F : Finset (Sym2 (Fin 5))} {a b : Fin 5} {l : List (Fin 5)}
    (ok : Admissible bow {0, 1, 2} F (a, l, b)) (non : l ≠ []) : a = 0 ∧ b = 0 := by
  apply closed_at_attachment bow ok non
  exact (by decide +kernel : ∀ u ∈ ({0, 1, 2} : Finset (Fin 5)),
    ∀ v ∉ ({0, 1, 2} : Finset (Fin 5)), bow.Adj u v → u = 0)

-- The existing cycle-started open-ear predicate really does fail for the whole bow tie.
example : ¬(⊤ : bow.Subgraph).HasOpenEarDecomposition := by
  intro ears
  have two := (bow.isVertexConnected_two_iff_hasOpenEarDecomposition).mpr ears
  let S : Set (Fin 5) := (↑({0} : Finset (Fin 5)) : Set (Fin 5))ᶜ
  let H := bow.induce S
  let u : S := ⟨1, by decide +kernel⟩
  let v : S := ⟨3, by decide +kernel⟩
  obtain ⟨p⟩ := two.connected_compl_singleton (by decide) 0 u v
  have stays {x y : S} (w : H.Walk x y) : side x.val ↔ side y.val := by
    induction w with
    | nil => rfl
    | cons edge _ ih =>
      rename_i a b _ _
      have az : a.val ≠ 0 := by simpa [S] using a.prop
      have bz : b.val ≠ 0 := by simpa [S] using b.prop
      exact ((edge.2.resolve_left az).resolve_left bz).trans ih
  exact (by decide : ¬side 3) ((stays p).mp (by decide))

-- A nontrivial open ear 1--3--4--2 and then a single missing edge 0--3.
-- Omitting the last ear spans every vertex but fails exact edge coverage.
private def es : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(2, 0), s(1, 3), s(3, 4), s(4, 2), s(0, 3)}
private def chord := fromEdgeSet (es : Set (Sym2 (Fin 5)))
private instance : DecidableRel chord.Adj := fun u v => decidable_of_iff
  (s(u, v) ∈ es ∧ u ≠ v) (by rw [chord, fromEdgeSet_adj]; rfl)
private def firstTwo : List (Ear (Fin 5)) := [(0, [1, 2], 0), (1, [3, 4], 2)]
example : replay chord {0} ∅ firstTwo = false := by decide +kernel
example : replay chord {0} ∅ (firstTwo ++ [(0, [], 3)]) = true := by decide +kernel
example : replay chord {0} ∅ (firstTwo ++ [(0, [], 1), (0, [], 3)]) = false := by decide +kernel
example : checkEar chord {0, 1, 2} ∅ (0, [3], 1) = false := by decide +kernel

-- Exercise the full generator, not only its verifier: the singleton accepts the
-- empty list, a triangle succeeds and a two-vertex edge rejects from a complete order.
example : build (⊥ : SimpleGraph (Fin 1)) 0 [0] = some [] := by decide +kernel
example : (build (completeGraph (Fin 3)) 0 [0, 1, 2]).isSome = true := by decide +kernel
example : build (completeGraph (Fin 2)) 0 [0, 1] = none := by decide +kernel
example : ¬IsFactorCritical (completeGraph (Fin 2)) := by
  rw [← build_iff _ 0 [0, 1] (by decide +kernel)]
  rw [show build (completeGraph (Fin 2)) 0 [0, 1] = none by decide +kernel]; simp

-- An admissible ear can be the wrong first choice. The 5-cycle plus the chords
-- 0--2 and 2--4 contains the triangle 0--2--4--0, but its remaining vertices 1,3
-- cannot be paired. Search skips that dead end and returns the spanning 5-cycle
-- followed by the two missing edges.
private def fiveEdges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(0, 2), s(2, 4)}
private def five := fromEdgeSet (fiveEdges : Set (Sym2 (Fin 5)))
private instance : DecidableRel five.Adj := fun u v => decidable_of_iff
  (s(u, v) ∈ fiveEdges ∧ u ≠ v) (by rw [five, fromEdgeSet_adj]; rfl)
private def dead : Ear (Fin 5) := (0, [2, 4], 0)
private def rightEars : List (Ear (Fin 5)) := [(0, [1, 2, 3, 4], 0), (0, [], 2), (2, [], 4)]
example : checkEar five {0} ∅ dead = true := by decide +kernel
example : search five (dead :: rightEars) 3 {0} ∅ = some rightEars := by decide +kernel
example (F : Finset (Sym2 (Fin 5))) : ¬∃ L, replay five {0, 2, 4} F L = true := by
  rintro ⟨L, ok⟩
  obtain ⟨M, pm⟩ := nice_of_replay five ok
  let T : Set (Fin 5) := (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5))ᶜ
  let x : T := ⟨1, by decide +kernel⟩
  obtain ⟨y, e, _⟩ := Subgraph.isPerfectMatching_iff.mp pm x
  have h : five.Adj 1 y.val := M.adj_sub e
  have no : ∀ y : Fin 5, y ∉ ({0, 2, 4} : Finset (Fin 5)) → ¬five.Adj 1 y := by decide +kernel
  exact no _ y.prop h
