/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientedColoringDefs

namespace MetaMathlibExt.Complexity.NPComplete.OrientedColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : OrientedColoringInstance) :
    orientedColoringDec k (bitEncode i) = true ↔ WellFormed i ∧ OrientedColoringFeasible k i := by
  simp [orientedColoringDec, bitDecode_bitEncode]

/-- The tournament on two colors with the single arc `0 → 1`. -/
private def arc01 : Digraph (Fin 2) where
  Adj a b := a = 0 ∧ b = 1

/-- Every vertex other than `v₁` gets color `0` and `v₁` gets color `1`. -/
private def colorAt (v₁ : ℕ) : ℕ → Fin 2 := fun v => if v = v₁ then 1 else 0

/-- `arc01` is a loopless orientation. -/
private theorem arc01_oriented :
    (∀ a, ¬ arc01.Adj a a) ∧ ∀ a b, arc01.Adj a b → ¬ arc01.Adj b a := by
  refine ⟨fun a h => ?_, fun a b h h' => ?_⟩
  · exact absurd (h.1.symm.trans h.2) (by decide)
  · exact absurd (h.1.symm.trans h'.2) (by decide)

/-- The arc `0 → 1` maps to the arc `0 → 1` of `arc01`: two colors suffice. -/
example : orientedColoringDec 2 (bitEncode ((2, [(0, 1)]) : OrientedColoringInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)]) : OrientedColoringInstance) := by unfold WellFormed; decide
  have hf : OrientedColoringFeasible 2 ((2, [(0, 1)]) : OrientedColoringInstance) :=
    ⟨arc01, colorAt 1, arc01_oriented.1, arc01_oriented.2, by
      simp [colorAt, arc01]⟩
  simp [orientedColoringDec, bitDecode_bitEncode, hw, hf]

/-- The directed path `0 → 1 → 2` needs three colors: with two, `0` and `2` get the same color,
and the arcs `c 0 → c 1` and `c 1 → c 2` would be opposite. -/
example : WellFormed ((3, [(0, 1), (1, 2)]) : OrientedColoringInstance) ∧
    orientedColoringDec 2 (bitEncode ((3, [(0, 1), (1, 2)]) : OrientedColoringInstance)) =
      false := by
  have h : ¬ OrientedColoringFeasible 2 ((3, [(0, 1), (1, 2)]) : OrientedColoringInstance) := by
    rintro ⟨T, c, hirr, hanti, harc⟩
    have h01 : T.Adj (c 0) (c 1) := harc (0, 1) (by simp)
    have h12 : T.Adj (c 1) (c 2) := harc (1, 2) (by simp)
    have hne1 : c 0 ≠ c 1 := fun e => hirr _ (e ▸ h01)
    have hne2 : c 1 ≠ c 2 := fun e => hirr _ (e ▸ h12)
    have e : c 2 = c 0 := by
      revert hne1 hne2
      generalize c 0 = a
      generalize c 1 = b
      generalize c 2 = d
      revert a b d
      decide
    exact hanti _ _ h01 (e ▸ h12)
  exact ⟨by unfold WellFormed; decide, by simp [orientedColoringDec, bitDecode_bitEncode, h]⟩

/-- Orientation matters: with both arcs into `1`, as in `0 → 1 ← 2`, two colors suffice. -/
example : OrientedColoringFeasible 2 ((3, [(0, 1), (2, 1)]) : OrientedColoringInstance) :=
  ⟨arc01, colorAt 1, arc01_oriented.1, arc01_oriented.2, by simp [colorAt, arc01]⟩

/-- The coloring is a map from all of `ℕ`, so with no colors even the graph with no vertices is
rejected. -/
example : ¬ OrientedColoringFeasible 0 ((0, []) : OrientedColoringInstance) :=
  fun ⟨_, c, _⟩ => (c 0).elim0

/-- A repeated arc is malformed, although two colors color it. -/
example : OrientedColoringFeasible 2 ((2, [(0, 1), (0, 1)]) : OrientedColoringInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (0, 1)]) : OrientedColoringInstance) :=
  ⟨⟨arc01, colorAt 1, arc01_oriented.1, arc01_oriented.2, by simp [colorAt, arc01]⟩,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : orientedColoringDec k [true] = false := by
  have h : bitDecode (α := OrientedColoringInstance) [true] = none := rfl
  simp [orientedColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.OrientedColoring
