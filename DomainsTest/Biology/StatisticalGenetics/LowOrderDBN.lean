/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LowOrderDBN
import Mathlib.Tactic.NormNum

/-!
# Tests for low-order conditional dependence DAGs
-/

open Finset MetaMathlibExt.FiniteWeight Domains.Biology.StatisticalGenetics.LowOrderDBN

-- A law on four binary genes (the target `0` and three previous genes `1, 2, 3`) in which the
-- target copies gene `1`: weight `1/16` on each configuration with `x 0 = x 1`.
private noncomputable def lawDep : (Fin 4 → Fin 2) → ℝ := fun x => if x 0 = x 1 then 1 / 16 else 0

-- Its weights are nonnegative.
private theorem lawDep_nonneg : ∀ x, 0 ≤ lawDep x := by
  intro x; unfold lawDep; split_ifs <;> norm_num

-- Given local Markovness for the parent set `{1}` (an input), gene `3` is a low-order non-edge with
-- a conditioning set of size `1` containing the parent, and a full-order non-edge.
example
    (hloc : CondIndep lawDep {0} (↑(({1, 2, 3} : Finset (Fin 4)) \ {1})) ↑({1} : Finset (Fin 4))) :
    ∃ Q : Finset (Fin 4), Q ⊆ ({1, 2, 3} : Finset (Fin 4)).erase 3 ∧ Q.card = 1 ∧
      ({1} : Finset (Fin 4)) ⊆ Q ∧ CondIndep lawDep {0} {3} ↑Q :=
  nonParent_lowOrder lawDep_nonneg (by decide) (by decide) hloc (by decide) (by decide)
    (by decide) (by decide)

example
    (hloc : CondIndep lawDep {0} (↑(({1, 2, 3} : Finset (Fin 4)) \ {1})) ↑({1} : Finset (Fin 4))) :
    CondIndep lawDep {0} {3} ↑(({1, 2, 3} : Finset (Fin 4)).erase 3) :=
  nonParent_fullOrder lawDep_nonneg (by decide) (by decide) hloc (by decide) (by decide)

-- The XOR law: every pairwise marginal is `1/4`, yet the joint mass at `(0, 0, 0)` is `1/4`, not
-- the product `1/8` of the single-gene marginals.
example : ∑ c, xorLaw 0 1 c = 1 / 4 := xorLaw_pairwise.1 0 1

example : xorLaw 0 0 0 = 1 / 4 := by simp [xorLaw]

example : xorLaw 0 0 0 ≠ 1 / 8 := by
  have := xorLaw_not_product; norm_num at this ⊢; exact this

-- A non-XOR pattern has mass zero.
example : xorLaw 1 1 1 = 0 := by unfold xorLaw; simp (config := { decide := true })
