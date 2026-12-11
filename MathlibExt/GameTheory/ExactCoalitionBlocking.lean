/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.NontransferableUtility
public import MathlibExt.GameTheory.Nucleolus
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact blocking and individual rationality in TU games

A coalition that can strictly improve on every member's payoff with free disposal can do so
while distributing its entire worth. Singletons then give the individual rationality of every
core allocation. Neither statement assumes nonnegative worths, monotonicity or superadditivity.

Source: M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994),
§13.2, Definition 258.2, and §14.2, p. 278 (imputations).
-/

public section

namespace MathlibExt.GameTheory

open Finset ShapleyValue BondarevaShapleyWanted Nucleolus

variable {ι : Type*}

/-- In a normalized transferable-utility game, blocking is equivalent to a strictly improving
exact division of the coalition's worth. Nonmembers receive no guarantee. The empty coalition
cannot block, even though every payoff vector divides its zero worth exactly.

Source: Osborne and Rubinstein (1994), Definition 258.2. -/
theorem ShapleyValue.CoopGame.blocks_iff_exact_division (v : CoopGame ι) (S : Finset ι)
    (x : ι → ℝ) : v.toNTUGame.Blocks S x ↔ S.Nonempty ∧
      ∃ y : ι → ℝ, (∑ i ∈ S, y i) = v.charFun (S : Set ι) ∧ ∀ i ∈ S, x i < y i := by
  classical
  by_cases hn : S.Nonempty
  · rw [NTUGame.blocks_iff_of_nonempty hn, and_iff_right hn]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨k, hk⟩ := hn
      let slack := v.charFun (S : Set ι) - ∑ i ∈ S, y i
      have hs : 0 ≤ slack := sub_nonneg.mpr (CoopGame.mem_feasible_toNTUGame.mp hy)
      refine ⟨fun i => y i + if k = i then slack else 0, ?_, fun i hi => ?_⟩
      · simp [sum_add_distrib, hk, slack]
      · apply (hxy i hi).trans_le
        apply le_add_of_nonneg_right
        split <;> first | exact hs | exact le_rfl
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, CoopGame.mem_feasible_toNTUGame.mpr hy.le, hxy⟩
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Every core allocation is an imputation: the singleton-coalition inequalities are exactly
individual rationality, and the grand-coalition budget is distributed in full.

Source: Osborne and Rubinstein (1994), proof of Proposition 279.2(a). -/
theorem BondarevaShapleyWanted.IsCoreAllocation.mem_imputations [Fintype ι] {v : CoopGame ι}
    {x : ι → ℝ} (hx : IsCoreAllocation v x) : x ∈ imputations v := by
  refine ⟨hx.1, fun i => ?_⟩
  simpa using hx.2 {i}

end MathlibExt.GameTheory
