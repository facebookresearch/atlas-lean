/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LinearContinuationStates
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Two pairs of repeated bits, adjacent or interleaved

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3)–(4), p. 161; the two coordinate orders and the exact trim and total widths are examples for the trellis results derived here.
-/

open Finset InformationTheory.LinearTrellis
private abbrev W := Fin 4 → ZMod 2
private abbrev valid (w : W) := w 0 = w 1 ∧ w 2 = w 3
private def pairs : Submodule (ZMod 2) W where
  carrier := {x | valid x}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun ha hb ↦ ⟨congrArg₂ (· + ·) ha.1 hb.1, congrArg₂ (· + ·) ha.2 hb.2⟩
  smul_mem' := fun r _ ha ↦ ⟨congrArg (r * ·) ha.1, congrArg (r * ·) ha.2⟩
private def row (S : Finset (Fin 4)) (x : W) :=
  univ.filter fun y ↦ mask S y = (0 : W) ∧ valid (mask S x + y)
private lemma bridge (S : Finset (Fin 4)) (x : W) : ↑(row S x) = suffixes pairs S x := by
  ext; simp [row, suffixes, pairs]
private def counts (S : Finset (Fin 4)) :=
  (((univ.filter valid).image (row S)).card, (univ.image (row S)).card)
private lemma measured (S : Finset (Fin 4)) : counts S =
    (Nat.card (state pairs S).range, (Set.range (suffixes pairs S)).ncard) := by
  let f (z : Finset W) : Set W := z
  have lift (U : Finset W) : (U.image (row S)).card = (suffixes pairs S '' (U : Set W)).ncard := by
    rw [← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (show Function.Injective f from coe_injective),
      coe_image, Set.image_image]; simp only [f, bridge]
  have full := lift univ
  rw [coe_univ, Set.image_univ] at full
  have trimmed := lift (univ.filter valid)
  have eq : suffixes pairs S '' (↑(univ.filter valid) : Set W) =
      Set.range fun c : pairs ↦ suffixes pairs S c.val := by
    ext t; constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, (mem_filter.mp hc).2⟩, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c.val, mem_filter.mpr ⟨mem_univ _, c.property⟩, rfl⟩
  rw [eq, classes] at trimmed; exact congrArg₂ Prod.mk trimmed full

-- Left entry: number of live states. Right entry: number reached by all prefixes.
-- Once both bits of the first pair are read, they can be forgotten if they agree.
-- Reading one bit of each pair instead requires remembering both; there is no dead prefix.
private lemma middle : counts {0, 1} = (1, 2) ∧ counts {0, 2} = (4, 4) := by decide
example : Nat.card (state pairs {0, 1}).range = 1 ∧ Nat.card (state pairs {0, 2}).range = 4 := by
  simpa only [measured] using And.intro (congrArg Prod.fst middle.1) (congrArg Prod.fst middle.2)
example : (Set.range (suffixes pairs {0, 1})).ncard = 2 ∧
    (Set.range (suffixes pairs {0, 2})).ncard = 4 := by
  simpa only [measured] using And.intro (congrArg Prod.snd middle.1) (congrArg Prod.snd middle.2)

-- Complete trim/total profiles have live peaks two versus four, not just different middle layers.
example : ([∅, {0}, {0, 1}, {0, 1, 2}, univ].map counts) =
    [(1, 1), (2, 2), (1, 2), (2, 3), (1, 2)] ∧
    ([∅, {0}, {0, 2}, {0, 1, 2}, univ].map counts) =
    [(1, 1), (2, 2), (4, 4), (2, 3), (1, 2)] := by decide
