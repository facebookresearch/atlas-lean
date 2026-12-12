/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlassDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlass

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ThreeDimensionalIsingSpinGlassInstance) :
    threeDimensionalIsingSpinGlassDec (bitEncode i) = true ↔ WellFormed i ∧ ThreeDimensionalIsingSpinGlassFeasible i := by
  simp [threeDimensionalIsingSpinGlassDec, bitDecode_bitEncode]

/-- `intOf` reads a pair of naturals as their difference. -/
example : intOf (0, 1) = -1 ∧ intOf (3, 1) = 2 := by decide

/-- Two vertically adjacent sites of a `1 × 1 × 2` box, with the coupling `J` and the threshold
`K`, both as pairs. -/
private abbrev pair (J K : ℕ × ℕ) : ThreeDimensionalIsingSpinGlassInstance :=
  ((1, 1, 2), [(((0, 0), 0), ((0, 0), 1), J)], K)

/-- The two sites are adjacent in the cubic lattice. -/
private theorem adj_pair : lattice.Adj ((0, 0), 0) ((0, 0), 1) := by
  simp [SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj, Nat.covBy_iff_add_one_eq]

/-- With coupling `1`, aligned spins reach energy `-1`. -/
example : threeDimensionalIsingSpinGlassDec (bitEncode (pair (1, 0) (0, 1))) = true :=
  (dec_bitEncode _).2 ⟨⟨by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by unfold InBox; decide, by unfold InBox; decide, adj_pair, by decide, by decide⟩, by decide⟩,
    fun _ => true, by decide⟩

/-- One coupling of strength `1` never brings the energy below `-1`. -/
example :
    WellFormed (pair (1, 0) (0, 2)) ∧
      threeDimensionalIsingSpinGlassDec (bitEncode (pair (1, 0) (0, 2))) = false := by
  have hf : ¬ ThreeDimensionalIsingSpinGlassFeasible (pair (1, 0) (0, 2)) := by
    rintro ⟨s, hs⟩
    simp only [energy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
    revert hs
    generalize s ((0, 0), 0) = a
    generalize s ((0, 0), 1) = b
    cases a <;> cases b <;> decide
  refine ⟨⟨by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by unfold InBox; decide, by unfold InBox; decide, adj_pair, by decide, by decide⟩, by decide⟩,
    by simp [threeDimensionalIsingSpinGlassDec, bitDecode_bitEncode, hf]⟩

/-- A coupling of strength `2` is malformed, although it reaches the threshold. -/
example :
    ThreeDimensionalIsingSpinGlassFeasible (pair (2, 0) (0, 0)) ∧
      threeDimensionalIsingSpinGlassDec (bitEncode (pair (2, 0) (0, 0))) = false := by
  have hw : ¬ WellFormed (pair (2, 0) (0, 0)) := by
    rintro ⟨h, -⟩
    have := (h _ (List.mem_singleton_self _)).2.2.2.2
    exact absurd this (by decide)
  exact ⟨⟨fun _ => true, by decide⟩,
    by simp [threeDimensionalIsingSpinGlassDec, bitDecode_bitEncode, hw]⟩

/-- Sites two apart are not adjacent in the lattice. -/
example : ¬ lattice.Adj ((0, 0), 0) ((0, 0), 2) := by
  simp [SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj, Nat.covBy_iff_add_one_eq]

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeDimensionalIsingSpinGlassDec [true] = false := by
  have h : bitDecode (α := ThreeDimensionalIsingSpinGlassInstance) [true] = none := rfl
  simp [threeDimensionalIsingSpinGlassDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalIsingSpinGlass
