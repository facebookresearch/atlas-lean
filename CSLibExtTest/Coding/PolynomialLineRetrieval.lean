/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.PolynomialLineRetrieval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Three-server retrieval of a two-bit-addressed Boolean table

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), p. 273; the exercise requests a PIR construction. The field-five transcript, constant-line case and communication checks are explicit tests here.
-/

open Cslib.CodingTheory.LineRetrieval MetaMathlibExt.Complexity.KeyTheorems.Algebrization
open scoped ENNReal
private abbrev F := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev Word := Fin 2 → Bool
private def table (b : Word) := decide (b = fun _ ↦ true)
private def nodes : Fin 3 ↪ F := ⟨![1, 2, 3], by decide⟩
private noncomputable def names : Fin 4 ≃ Word := Fintype.equivOfCardEq (by decide)
private abbrev direction : Fin 2 → F := ![1, 2]

private lemma product_answer (q : Fin 2 → F) : multilinearExt table q = q 0 * q 1 := by
  unfold multilinearExt; rw [Finset.sum_eq_single (fun _ ↦ true)]
  · simp [table, Fin.prod_univ_two]
  · intro b _ h; simp [table, h]
  · simp

-- At the true entry, three distinct servers return 1,0,3. The second server's zero reply
-- does not by itself reveal the requested bit; the interpolation using all three is one.
private lemma transcript : (fun j ↦ multilinearExt table
    (point (address (fun _ ↦ true)) direction (nodes j))) = ![1, 0, 3] := by
  funext j; rw [product_answer]; fin_cases j <;> decide
example : recover nodes ![1, 0, 3] = 1 := by
  rw [← transcript, decode table _ _ nodes (by decide)]; decide

-- The same direction through (true,false) gives 4,2,4 and interpolates to zero.
example : recover nodes ![4, 2, 4] = 0 := by
  have h : (fun j ↦ multilinearExt table
      (point (address ![true, false]) direction (nodes j))) = ![4, 2, 4] := by
    funext j; rw [product_answer]; fin_cases j <;> decide
  rw [← h, decode table _ _ nodes (by decide)]; decide

-- Evaluations may all coincide. Correctness includes this coin and arbitrary table bits.
example (db : Fin 4 → Bool) (i : Fin 4) : let p := scheme names.toEmbedding nodes
    p.reconstruct (p.query i 0).2 (fun j ↦ p.answer j db ((p.query i 0).1 j)) = db i :=
  correct names.toEmbedding nodes (by decide) db i 0

-- Five-element field: each two-coordinate request costs ceil(log₂25)=5 bits, each answer
-- costs ceil(log₂5)=3 bits, not two rounded-up coordinate costs for the request.
example : (scheme names.toEmbedding nodes).communication = 24 := by
  rw [(communication _ _).2.2]; decide
example (i : Fin 4) (j : Fin 3) (q : Fin 2 → F) :
    (scheme names.toEmbedding nodes).queryLaw j i q = (25 : ℝ≥0∞)⁻¹ := by
  rw [query_mass _ _ _ _ (show nodes j ≠ 0 from (by decide : ∀ a, nodes a ≠ 0) j)]
  norm_num [ZMod.card]

-- All three nonzero parameters give the same point on a constant line.
example (i : Fin 4) (j : Fin 3) : point (address (F := F) (names i)) 0 (nodes j) =
    address (names i) := by funext u; simp [point]

-- Three responders need at least four field elements in this distinct-nonzero-node scheme.
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
example : ¬ ∃ t : Fin 3 ↪ ZMod 3, ∀ j, t j ≠ 0 := by
  rw [nodes_iff (ZMod 3) 2]; decide
