/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.FixedSpaceDistribution
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.NormNum

namespace Matrix.GeneralLinearGroup

private noncomputable abbrev proportion (p n k : ℕ) [Fact p.Prime] : ℚ :=
  (Nat.card {A : GL (Fin n) (ZMod p) //
    Module.finrank (ZMod p) (LinearMap.ker (A.val.toLin' - LinearMap.id)) = k} : ℚ) /
    Nat.card (GL (Fin n) (ZMod p))

private theorem small (p n k : ℕ) [Fact p.Prime] (hk : k ≤ n) :
    proportion p n k = ((∏ l ∈ Finset.range k, (p ^ k - p ^ l) : ℕ) : ℚ)⁻¹ *
      ∑ i ∈ Finset.range (n - k + 1), (-1 : ℚ) ^ i /
        ((p : ℚ) ^ (k * i) * ∏ j ∈ Finset.range i, ((p : ℚ) ^ (j + 1) - 1)) := by
  have h := proportion_finrank_fixedSpace (ZMod p) n k hk
  dsimp only at h
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card, Matrix.card_GL_field (𝔽 := ZMod p) k,
    ZMod.card, ← Finset.prod_range (fun l => p ^ k - p ^ l)] at h
  exact h

local macro "small_fixed" : tactic => `(tactic|
  norm_num [small, Finset.prod_range_succ, Finset.sum_range_succ])

example : proportion 2 2 0 = 1 / 3 := by small_fixed
example : proportion 2 2 1 = 1 / 2 := by small_fixed
example : proportion 2 2 2 = 1 / 6 := by small_fixed
example : proportion 3 2 1 = 5 / 12 := by small_fixed
example : proportion 2 0 0 = 1 := by small_fixed

-- Enumerate the binary 2-by-2 matrices directly. Among the invertibles, a one-dimensional
-- fixed space means A-I is singular but nonzero.
private abbrev oneDim (v : Fin 4 → ZMod 2) : Prop :=
  v 0 * v 3 - v 1 * v 2 ≠ 0 ∧ (v 0 - 1) * (v 3 - 1) - v 1 * v 2 = 0 ∧
    ¬(v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1)

example : (Finset.univ.filter oneDim).card = 3 := by decide

end Matrix.GeneralLinearGroup
