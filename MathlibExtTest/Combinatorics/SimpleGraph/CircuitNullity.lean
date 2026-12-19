/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.SimpleGraph.CircuitNullity
import all MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams
import all Mathlib.Logic.Equiv.Fin.Rotate

open MetaMathlibExt MetaMathlibExt.PartialChordDiagram.Interlace Finset Module

private def diagram {n : ℕ} (f : Fin n → Fin n) (h : Function.Involutive f) :
    PartialChordDiagram n := ⟨⟨f, f, h, h⟩, Equiv.ext h⟩

-- Three mutually crossing chords on 0,...,5; position 6 is unpaired.
private abbrev K := diagram (![3, 4, 5, 0, 1, 2, 6] : Fin 7 → Fin 7) (by
  unfold Function.Involutive; decide +kernel)
private abbrev z : Axis K → ZMod 2 := fun _ => 1
example : K.arcCount = 3 ∧ K.boundaryCount = 2 ∧ K.genus = 1 := by decide +kernel
example : ∀ a b, (graph K).Adj a b ↔ a ≠ b := by decide +kernel
example : ((graph K).adjMatrix (ZMod 2)).rank = 2 := by
  rw [← twice_genus]; decide +kernel
example : (linear K).genus = 1 := by rw [← genus_agrees]; decide +kernel
example : ∀ c, difference K (integral K z) c = 1 := by decide +kernel
-- The normalized nonzero kernel labeling alternates up to the unpaired position.
example : integral K z = (![0, 1, 0, 1, 0, 1, 0] : Fin 7 → ZMod 2) := by decide +kernel
example : integral K z ∈ colors K := by
  change ∀ i, integral K z (K.boundaryPerm i) = integral K z i; decide +kernel
example : (∑ S : Finset (Axis K), (2 : ℕ) ^ ((switches K S).boundaryCount - 1)) = 12 := by
  decide +kernel
example : (univ.filter (fun S : Finset (Axis K) => (switches K S).boundaryCount = 1)).card = 4 := by
  decide +kernel

-- The paired positions in this directed multigraph give a concrete circuit partition.
-- Each incoming label i has head min(i,partner i); the edge after i starts there.
private def G : MetaMathlibExt.LabeledDigraph (Fin 7) (Fin 7) Unit :=
  ⟨fun i => min ((finRotate 7).symm i) (K.val ((finRotate 7).symm i)),
    fun i => min i (K.val i), fun _ => ()⟩
private lemma tour (i : Fin 7) : G.tgt i = G.src (finRotate 7 i) := by simp [G]
private lemma paired : ∀ i j, G.tgt i = G.tgt j ↔ i = j ∨ i = K.val j := by decide +kernel
example : Nat.card {p : Equiv.Perm (Fin 7) // ∀ i, G.tgt i = G.src (p i)} = 8 := by
  rw [← Nat.card_congr (directedPartitions K G tour paired), Nat.card_eq_fintype_card,
    Fintype.card_finset]; decide +kernel

-- Chords (0,2), (1,4), (3,5) give a path. The two end chords do not cross,
-- so switching just these two leaves three circuits (principal nullity two).
private abbrev P := diagram (![2, 4, 0, 5, 1, 3] : Fin 6 → Fin 6) (by
  unfold Function.Involutive; decide +kernel)
private abbrev ends : Finset (Axis P) := univ.filter fun c => c.val ≠ 1
example : check P ends 2 = true ∧ check P ends 1 = false := by decide +kernel
example : finrank (ZMod 2) (((graph P).adjMatrix (ZMod 2)).submatrix
    (fun c : ↥ends => c.val) (fun c : ↥ends => c.val)).mulVecLin.ker = 2 :=
  (check_spec P ends 2).mp (by decide +kernel)
-- Empty backbone is different from a nonempty backbone with no chords.
private abbrev emptyD : PartialChordDiagram 0 := ⟨1, by simp⟩
private abbrev bareD : PartialChordDiagram 4 := ⟨1, by simp⟩
example : emptyD.boundaryCount = 0 ∧ emptyD.genus = 0 ∧ bareD.arcCount = 0 ∧
    bareD.boundaryCount = 1 := by decide +kernel

-- Two adjacent switched positions are two fixed points of the resulting permutation,
-- each a circuit in its own right. Counting only nontrivial permutation cycles is wrong.
private abbrev adjacent := diagram (![1, 0] : Fin 2 → Fin 2) (by
  unfold Function.Involutive; decide +kernel)
example : adjacent.boundaryPerm = 1 ∧ adjacent.boundaryCount = 2 := by decide +kernel
-- The eight compatible successor permutations have total weight 12 at x=2, without
-- enumerating all 7! permutations to obtain the value.
example : (∑ p : {p : Equiv.Perm (Fin 7) // ∀ i, G.tgt i = G.src (p i)},
    (2 : ℕ) ^ (cycleQuotientCount p.val - 1)) = 12 := by
  rw [directed_sum K G tour paired, ← circuit_sum]; decide +kernel

-- The empty principal block has nullity zero in both examples, but the empty backbone
-- itself has no circuit and the count-minus-one certificate does not apply to it.
example : check emptyD ∅ 0 = false ∧ check bareD ∅ 0 = true := by decide +kernel
