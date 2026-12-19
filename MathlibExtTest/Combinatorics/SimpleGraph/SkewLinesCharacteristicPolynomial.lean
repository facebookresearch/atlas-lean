/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SkewLinesCharacteristicPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

/-!
# The binary skew-line graph

First test the public characteristic polynomial and adjacency relation on actual coordinate spans.
Then check the parameters independently in a finite enumeration of binary lines.
-/

namespace SimpleGraph.SkewLines.Examples

open Module Submodule Polynomial SimpleGraph

private abbrev F := ZMod 2
private abbrev Line := {U : Submodule F (Fin 4 → F) // finrank F U = 2}

open scoped Classical in
example :
    letI : Fintype Line := Fintype.ofFinite _
    ((skewLineGraph F).adjMatrix ℝ).charpoly = (X - 16) * (X + 4) ^ 14 * (X - 2) ^ 20 := by
  have h := SkewLines.charpoly_adjacency (ZMod 2)
  norm_num [ZMod.card] at h
  exact h

private noncomputable abbrev basis := Pi.basisFun F (Fin 4)

private noncomputable def coord (s : Finset (Fin 4)) (hs : s.card = 2) : Line :=
  ⟨span F (basis '' (s : Set (Fin 4))), by
    rw [Set.image_eq_range]
    simpa [hs, Function.comp_def] using finrank_span_eq_card
      (basis.linearIndependent.comp (fun i : s ↦ i.val) Subtype.val_injective)⟩

private lemma basis_mem_coord {s : Finset (Fin 4)} {hs : s.card = 2} {i : Fin 4} :
    basis i ∈ (coord s hs).val ↔ i ∈ s :=
  ⟨fun h ↦ by_contra fun hi ↦ basis.linearIndependent.notMem_span_image hi h,
    fun hi ↦ subset_span ⟨i, hi, rfl⟩⟩

private noncomputable abbrev line01 := coord {0, 1} (by decide)
private noncomputable abbrev line23 := coord {2, 3} (by decide)
private noncomputable abbrev line02 := coord {0, 2} (by decide)

private lemma complement01_23 : IsCompl line01.val line23.val := by
  apply basis.linearIndependent.isCompl_span_image basis.span_eq
  constructor
  · rw [Set.disjoint_left]
    decide
  · rw [codisjoint_iff]
    ext i
    change (i ∈ ({0, 1} : Finset (Fin 4)) ∨ i ∈ ({2, 3} : Finset (Fin 4))) ↔ True
    revert i
    decide

example : (skewLineGraph F).Adj line01 line23 := by
  refine ⟨?_, complement01_23.disjoint.eq_bot⟩
  intro h
  have h₀ : basis 0 ∈ line01.val := basis_mem_coord.mpr (by decide)
  rw [h] at h₀
  exact (by decide : 0 ∉ ({2, 3} : Finset (Fin 4))) (basis_mem_coord.mp h₀)

example : line01 ≠ line02 ∧ ¬ (skewLineGraph F).Adj line01 line02 := by
  constructor
  · intro h
    have h₁ : basis 1 ∈ line01.val := basis_mem_coord.mpr (by decide)
    rw [h] at h₁
    exact (by decide : 1 ∉ ({0, 2} : Finset (Fin 4))) (basis_mem_coord.mp h₁)
  · intro h
    have h₀ : basis 0 ∈ line01.val ⊓ line02.val :=
      ⟨basis_mem_coord.mpr (by decide), basis_mem_coord.mpr (by decide)⟩
    rw [h.2, Submodule.mem_bot] at h₀
    exact basis.ne_zero 0 h₀

example (L : Line) : ¬ (skewLineGraph F).Adj L L := (skewLineGraph F).loopless.irrefl L

example : Nat.card Line = 35 := by
  rw [Submodule.card_submodule_finrank_eq_gaussBinom]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Module.finrank_pi, Fintype.card_fin]
  decide

/-! ## Independent enumeration using four-bit vectors

Addition is XOR. Two distinct nonzero vectors `a` and `b` span a line whose nonzero vectors
are `a`, `b`, `a ^^^ b`. Generate each line once by taking its two smallest vectors in order.
-/

-- Bit i of the mask records whether the line contains the nonzero vector encoded by i.
private def mask (a b : ℕ) := (1 <<< a) ||| (1 <<< b) ||| (1 <<< (a ^^^ b))

private def lines : List ℕ := (List.range 16).flatMap fun a ↦
  (List.range 16).filterMap fun b ↦
    if 0 < a ∧ a < b ∧ b < a ^^^ b then some (mask a b) else none

private def skew (u v : ℕ) : Bool := u &&& v == 0

private def common (u v : ℕ) := lines.countP (fun w ↦ skew u w && skew v w)

example : lines.Nodup ∧ lines.length = 35 := by decide

-- Check every entry of A², not only the coordinate witnesses below.
example : lines.all (fun u ↦ lines.all fun v ↦
    common u v == (if u = v then 16 else if skew u v then 6 else 8)) = true := by decide

-- e₀, e₁, e₂, e₃ have binary encodings 1, 2, 4, 8 respectively.
example : lines.countP (skew (mask 1 2)) = 16 := by decide
example : common (mask 1 2) (mask 4 8) = 6 := by decide
example : common (mask 1 2) (mask 1 4) = 8 := by decide

private def binaryAdj : Matrix (Fin lines.length) (Fin lines.length) ℕ :=
  fun i j ↦ if skew lines[i] lines[j] then 1 else 0

-- The diagonal of the adjacency square counts closed two-step walks.
example : Matrix.trace (binaryAdj ^ 2) = 560 := by
  rw [pow_two]
  decide

end SimpleGraph.SkewLines.Examples
