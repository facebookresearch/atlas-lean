/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Garbling.ArithmeticGadgets

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the arithmetic garbling gadgets

The expected values are computed separately: digits and bits of `7` in base `3`, a two-row
linear bit-composition table over `ZMod 9`, the CRT combination for the moduli `2, 3, 5`, and the
constant-division gates for `p = 3`, `k = 2` and `N = 4`.
-/

namespace Cslib.Crypto.Protocols.Garbling

open scoped BigOperators

-- `7 = 1 + 2 · 3`: the base-3 digits are `1` and `2`, written with two bits each.
example : bitDecomp 3 2 7 0 ⟨0, by decide⟩ = true ∧ bitDecomp 3 2 7 0 ⟨1, by decide⟩ = false ∧
    bitDecomp 3 2 7 1 ⟨0, by decide⟩ = false ∧ bitDecomp 3 2 7 1 ⟨1, by decide⟩ = true := by
  decide

-- Composing the bits of the digits `1` and `2` gives back `7` in `ZMod 9`.
example : bitComp 3 2 (bitDecomp 3 2 7) = 7 := by decide

-- A two-row table over `ZMod 9`: labels are `(index, bit)` pairs, and the hash is arbitrary.
private def hash : Fin 2 × Bool → Fin 2 → Fin 2 → ZMod 9 :=
  fun l i j => if l.2 then (4 : ZMod 9) + i + j else 2 * (l.1 : ZMod 9) + j
private def keyOf : Fin 2 → Bool → Fin 2 × Bool := fun i β => (i, β)
private def colour : Fin 2 → Bool := ![true, false]
private def slope : Fin 2 → ZMod 9 := ![1, 2]
private def coeffs : Fin 2 → ZMod 9 := ![2, 5]
private def shares : Fin 2 → Fin 2 → ZMod 9 := ![![3, 4], ![5, 6]]
private def bits : Fin 2 → Bool := ![true, true]

-- The evaluator gets the label `(8, 10) + 7 · (1, 2) = (6, 6)` of `2 · 1 + 5 · 1 = 7`, under the
-- key `(3, 4) + (5, 6) = (8, 1)`.
example : ∑ i, (linBCTable hash keyOf colour slope coeffs shares i (bits i ^^ colour i) -
      hash (keyOf i (bits i)) i) = ![6, 6] ∧
    affineWireLabel slope (∑ i, shares i, ∑ i, coeffs i * ((bits i).toNat : ZMod 9)) =
      ![6, 6] := by
  simp only [funext_iff, Finset.sum_apply, Pi.sub_apply, Pi.add_apply, linBCTable,
    affineWireLabel_apply]
  decide

-- With the seed `(1, 0)`, the key shares of `(8, 1)` are `(1, 0)` and `(7, 1)`; the active rows
-- `(1, 0) + 2 · (1, 2)` and `(7, 1) + 5 · (1, 2)` add up to the output label `(6, 6)`.
example : (∑ i, affineWireLabel slope
      (Fin.snoc (α := fun _ => Fin 2 → ZMod 9) ![![1, 0]] (![8, 1] - ∑ j, ![![1, 0]] j) i,
        coeffs i * ((bits i).toNat : ZMod 9))) = ![6, 6] := by
  simp only [funext_iff, Finset.sum_apply, affineWireLabel_apply]
  decide

-- For the moduli `2, 3, 5`: `M = (15, 10, 6)`, each `Mᵢ ≡ 1 (mod mᵢ)`, and the residues of `7`
-- are `(1, 1, 2)`, so the CRT combination is `15 + 10 + 12 = 37 ≡ 7 (mod 30)`.
example : crtCombination ![2, 3, 5] 7 = 37 := by
  have h₂ : (((30 / 2 : ℕ) : ZMod 2))⁻¹.val = 1 := by
    rw [show ((30 / 2 : ℕ) : ZMod 2) = 1 from by decide, ZMod.inv_one]
    rfl
  have h₃ : (((30 / 3 : ℕ) : ZMod 3))⁻¹.val = 1 := by
    rw [show ((30 / 3 : ℕ) : ZMod 3) = 1 from by decide, ZMod.inv_one]
    rfl
  have h₅ : (((30 / 5 : ℕ) : ZMod 5))⁻¹.val = 1 := by
    rw [show ((30 / 5 : ℕ) : ZMod 5) = 1 from by decide, ZMod.inv_one]
    rfl
  show 30 / 2 * (((30 / 2 : ℕ) : ZMod 2))⁻¹.val * (7 % 2) +
    (30 / 3 * (((30 / 3 : ℕ) : ZMod 3))⁻¹.val * (7 % 3) +
      (30 / 5 * (((30 / 5 : ℕ) : ZMod 5))⁻¹.val * (7 % 5) + 0)) = 37
  rw [h₂, h₃, h₅]

-- `k_E = 2` and `c = ⌈81/4⌉ = 21`: `21 · 7 = 147` and `⌊147/81⌋ = 1 = ⌊7/4⌋`, and
-- `7 - 4 · 1 = 3 = 7 mod 4`, in `ZMod 243`.
example : divStar 3 2 4 7 = 1 ∧ modStar 3 2 4 7 = 3 := by decide

-- The remainder gate reduces the CRT combination `37` modulo `30`: `30 ^ 2 ≤ 3 ^ 7`, so take
-- `k = 7` and work in `ZMod (3 ^ 15)`.
example : (modStar 3 7 30 (37 : ZMod (3 ^ (2 * 7 + 1)))).val = 7 := by decide

end Cslib.Crypto.Protocols.Garbling
