/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoBarTilingDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoBarTiling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts the encoding of an instance exactly when the instance is well
formed and feasible. -/
example (m k : ℕ) (i : TwoBarTilingInstance) :
    twoBarTilingDec m k (bitEncode i) = true ↔ WellFormed i ∧ TwoBarTilingFeasible m k i := by
  simp [twoBarTilingDec, bitDecode_bitEncode]

private theorem rejects_undecodable (m k : ℕ) (bits : List Bool)
    (h : bitDecode (α := TwoBarTilingInstance) bits = none) :
    twoBarTilingDec m k bits = false := by
  simp [twoBarTilingDec, h]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoBarTilingDec 2 3 [true] = false :=
  rejects_undecodable 2 3 [true] rfl

private theorem rejects_malformed (m k : ℕ) (i : TwoBarTilingInstance) (h : ¬ WellFormed i) :
    twoBarTilingDec m k (bitEncode i) = false := by
  simp [twoBarTilingDec, bitDecode_bitEncode, h]

/-- A cell listed twice makes the polygon malformed. -/
private theorem duplicate_not_wellFormed : ¬ WellFormed [(0, 0), (0, 0)] := by
  intro h
  exact absurd h.2.1 (by decide)

example : twoBarTilingDec 2 3 (bitEncode ([(0, 0), (0, 0)] : TwoBarTilingInstance)) = false :=
  rejects_malformed 2 3 _ duplicate_not_wellFormed

/-- Two cells that share no edge do not form a polygon. -/
private theorem disconnected_not_wellFormed : ¬ WellFormed [(0, 0), (2, 0)] := by
  rintro ⟨-, -, hconn⟩
  have hbot : CellGraph.induce {x | x ∈ [(0, 0), (2, 0)]} = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj]
  have h := hconn.preconnected ⟨(0, 0), by simp⟩ ⟨(2, 0), by simp⟩
  rw [hbot, SimpleGraph.reachable_bot] at h
  simp at h

example : twoBarTilingDec 2 3 (bitEncode ([(0, 0), (2, 0)] : TwoBarTilingInstance)) = false :=
  rejects_malformed 2 3 _ disconnected_not_wellFormed

/-- With `m = 2`, the `1 × 2` domino is tiled by one horizontal bar. -/
example : TwoBarTilingFeasible 2 3 [(0, 0), (1, 0)] :=
  ⟨[(false, (0, 0))], by decide⟩

/-- A single cell is a polygon. -/
example : WellFormed [(0, 0)] := by
  refine ⟨by simp, by simp, ?_⟩
  have : Nonempty {x : ℕ × ℕ | x ∈ [(0, 0)]} := ⟨⟨(0, 0), by simp⟩⟩
  refine ⟨fun u v => ?_⟩
  have huv : u = v := by
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    simp only [Set.mem_ofPred_eq, List.mem_singleton] at hu hv
    subst hu hv
    rfl
  exact huv ▸ .refl _

/-- With `m = 2` and `k = 3`, every bar covers at least two cells, so a single cell is not
tiled. -/
example : ¬ TwoBarTilingFeasible 2 3 [(0, 0)] := by
  rintro ⟨bs, h⟩
  have hl := h.length_eq
  rcases bs with _ | ⟨⟨v, p⟩, bs⟩
  · simp at hl
  · simp only [List.flatMap_cons, List.length_append] at hl
    cases v <;> simp [barCells] at hl <;> omega

end MetaMathlibExt.Complexity.NPComplete.TwoBarTiling
