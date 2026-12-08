/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HPFoldingDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (d : ℕ) (i : HPFoldingInstance) :
    hpFoldingDec d (bitEncode i) = true ↔
      HPFoldingFeasible d i := by
  simp [hpFoldingDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := HPFoldingInstance

open StatMech.Lattice (Site hypercubicLattice hypercubicLattice_adj)

/-- The string `HPPH` with bound `1`. -/
private abbrev hpph : HPFoldingInstance := ([true, false, false, true], 1)

/-- The string `HH` with bound `1`. -/
private abbrev hh : HPFoldingInstance := ([true, true], 1)

/-- The fold of `HPPH` around the unit square `(0, 0), (1, 0), (1, 1), (0, 1)` in `ℤ²`. -/
private def square : Fin 4 → Site 2 := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

/-- The square is a self-avoiding walk. -/
private theorem square_isFolding : IsFolding 2 hpph.1 square := by
  refine ⟨by unfold square; decide, fun a b h => (hypercubicLattice_adj _ _ _).2 ?_⟩
  have key : ∀ a b : Fin 4, b.1 = a.1 + 1 → ∑ i, (square a i - square b i).natAbs = 1 := by
    unfold square; decide
  exact key a b h

/-- Folded around the square, the two `H` ends touch: one H-H contact. -/
private theorem square_feasible : HPFoldingFeasible 2 hpph := by
  refine ⟨square, square_isFolding, Finset.card_pos.2 ⟨(0, 3), ?_⟩⟩
  simp only [contacts, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by decide, rfl, rfl, (hypercubicLattice_adj _ _ _).2 ?_⟩
  unfold square; decide

/-- The decision problem on `ℤ²` accepts `HPPH` with bound `1`. -/
example : hpFoldingDec 2 (bitEncode hpph) = true := (dec_bitEncode _ _).2 square_feasible

/-- Two residues are consecutive, so `HH` has no contact in any fold and any dimension. -/
private theorem hh_infeasible (d : ℕ) : ¬ HPFoldingFeasible d hh := by
  rintro ⟨f, -, hK⟩
  have : contacts d hh.1 f = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun ab hab => ?_
    simp only [contacts, Finset.mem_filter] at hab
    have := ab.2.2
    simp at this
    omega
  rw [this] at hK
  simp at hK

/-- It rejects `HH` with bound `1`. -/
example : hpFoldingDec 2 (bitEncode hh) = false := by
  simp [hpFoldingDec, bitDecode_bitEncode, hh_infeasible]

/-- The lattice `ℤ⁰` has a single site, so two residues cannot fold there: `HH` is rejected even
with bound `0`. -/
example : hpFoldingDec 0 (bitEncode (([true, true], 0) : Inst)) = false := by
  have hf : ¬ HPFoldingFeasible 0 (([true, true], 0) : Inst) := by
    rintro ⟨f, ⟨hinj, -⟩, -⟩
    exact absurd (hinj (Subsingleton.elim (f 0) (f 1))) (by decide)
  simp [hpFoldingDec, bitDecode_bitEncode, hf]

/-- Laid out straight in `ℤ¹`, `HH` meets the bound `0`; there is no well-formedness condition. -/
example : hpFoldingDec 1 (bitEncode (([true, true], 0) : Inst)) = true := by
  refine (dec_bitEncode _ _).2 ⟨![![0], ![1]], ⟨by decide, fun a b h => ?_⟩, Nat.zero_le _⟩
  rw [hypercubicLattice_adj]
  have key : ∀ a b : Fin 2, b.1 = a.1 + 1 →
      ∑ i, ((![![0], ![1]] : Fin 2 → Site 1) a i - (![![0], ![1]] : Fin 2 → Site 1) b i).natAbs =
        1 := by decide
  exact key a b h

/-- A lone continuation bit is a truncated instance encoding. -/
example (d : ℕ) : hpFoldingDec d [true] = false := by
  have h : bitDecode (α := HPFoldingInstance) [true] = none := rfl
  simp [hpFoldingDec, h]

end MetaMathlibExt.Complexity.NPComplete.HPFolding
