/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.CoordinateSampler

open Finset ComplexityTheory.CoordinateSampler

-- Select two fully independent positions in a nine-bit source with two free coordinates.
private def free : Finset (Fin 9) := {0, 1}
private def readTwo (s : Fin 9 × Fin 9) (j : Fin 2) := if j = 0 then s.1 else s.2
private def isZero (sb : (Fin 9 × Fin 9) × (free → Bool)) : Bool :=
  decide (∀ j, embed free sb.2 (readTwo sb.1 j) = false)

#guard hits free readTwo (0, 0) = 2
#guard hits free readTwo (1, 4) = 1
#guard hits free readTwo (7, 8) = 0
#guard (∑ s, hits free readTwo s) = 36
#guard (univ.filter (fun z ↦ isZero z)).card = 258
#guard (258 / 324 : ℚ) - 1 / 4 = 59 / 108

private theorem uniformTwo (j : Fin 2) (i : Fin 9) :
    Fintype.card (Fin 9) * (univ.filter (fun s ↦ readTwo s j = i)).card =
      Fintype.card (Fin 9 × Fin 9) := by revert j i; decide

example : let Z := univ.filter (fun sb : (Fin 9 × Fin 9) × (free → Bool) ↦
    ∀ j, embed free sb.2 (readTwo sb.1 j) = false)
    1 - (2 * free.card : ℚ) / 9 - 1 / 2 ^ 2 ≤
      (Z.card : ℚ) / (Fintype.card (Fin 9 × Fin 9) * 2 ^ free.card) - 1 / 2 ^ 2 :=
  zero_gap free readTwo uniformTwo

-- Three affine reads use only two random field elements. Every pair is uniform, although the
-- third read is determined by the first two. A single free bit is rarely seen.
private def aff (s : Fin 5 × Fin 5) (j : Fin 3) : Fin 5 := s.1 * (⟨j.val, by omega⟩ : Fin 5) + s.2

#guard decide (∀ (i j : Fin 3), i ≠ j → ∀ (y : Fin 5 × Fin 5),
  (univ.filter (fun s ↦ (aff s i, aff s j) = y)).card = 1)
#guard (∑ s, hits ({0} : Finset (Fin 5)) aff s) = 15
#guard (univ.filter (fun sb : (Fin 5 × Fin 5) × (({0} : Finset (Fin 5)) → Bool) ↦
  ∀ j, embed {0} sb.2 (aff sb.1 j) = false)).card = 37


-- The first of the two nine-position reads is true in 36 of 324 trials, exactly 2/(2·9).
#guard (univ.filter (fun sb : (Fin 9 × Fin 9) × (free → Bool) ↦
  embed free sb.2 (readTwo sb.1 0))).card = 36

example : 2 * Fintype.card (Fin 9) * (univ.filter (fun sb : (Fin 9 × Fin 9) × (free → Bool) ↦
    embed free sb.2 (readTwo sb.1 0))).card =
    Fintype.card (Fin 9 × Fin 9) * free.card * 2 ^ free.card :=
  true_count (S := Fin 9 × Fin 9) (I := Fin 9) free (fun s ↦ readTwo s 0) (uniformTwo 0)
