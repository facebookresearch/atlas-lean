/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AdditiveGames
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nonnegative combinations of unanimity games are superadditive

A unanimity game `u_T` satisfies `u_T(S) + u_T(U) ≤ u_T(S ∪ U)` for disjoint coalitions `S` and
`U`, since a nonempty `T` cannot lie inside both, so it is superadditive
(`isSuperadditive_unanimity`). Adding these inequalities with nonnegative coefficients shows that
every game `∑_T c_T u_T` with all `c_T ≥ 0` is superadditive
(`isSuperadditive_sum_smul_unanimity`), hence cohesive (`isCohesive_sum_smul_unanimity`). This is
the superadditivity behind Osborne and Rubinstein's proof of Proposition 293.1, which splits a game
into two such sums. A negative coefficient can break the inequality: `−u_{i,j}` gives
`0 + 0 > −1`. Superadditivity is `IsSuperadditive` from `AdditiveGames`.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  p. 258 (superadditivity) and the proof of Proposition 293.1, pp. 293–294.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ShapleyValue

open Finset

variable {Player : Type*} [DecidableEq Player]

/-- **Unanimity games are superadditive.** For disjoint finite coalitions `S` and `U`,
`u_T(S) + u_T(U) ≤ u_T(S ∪ U)`. -/
theorem isSuperadditive_unanimity (T : Finset Player) : IsSuperadditive (unanimity T) := by
  intro S U hSU
  by_cases hT : T = ∅
  · subst hT
    simp [unanimity_zero, charFun_zero]
  simp only [unanimity_charFun hT, coe_subset, coe_union]
  rw [← coe_union, coe_subset]
  obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.mpr hT
  by_cases hS : T ⊆ S <;> by_cases hU : T ⊆ U
  · exact absurd (hSU (singleton_subset_iff.mpr (hS ht)) (singleton_subset_iff.mpr (hU ht)))
      (by simp)
  · simp [hS, hU, subset_union_left.trans' hS]
  · simp [hS, hU, subset_union_right.trans' hU]
  · simp only [hS, hU, ite_false, add_zero]
    split_ifs <;> norm_num

/-- **Nonnegative combinations of unanimity games are superadditive** (Osborne and Rubinstein
1994, proof of Proposition 293.1). If every coefficient `c T` with `T ∈ s` is nonnegative, then
`∑_{T ∈ s} c_T u_T` is superadditive. -/
theorem isSuperadditive_sum_smul_unanimity (s : Finset (Finset Player)) (c : Finset Player → ℝ)
    (hc : ∀ T ∈ s, 0 ≤ c T) : IsSuperadditive (∑ T ∈ s, c T • unanimity T) := by
  intro S U hSU
  simp only [charFun_sum, charFun_smul, ← sum_add_distrib, ← mul_add]
  exact sum_le_sum fun T hT =>
    mul_le_mul_of_nonneg_left (isSuperadditive_unanimity T S U hSU) (hc T hT)

/-- **Nonnegative combinations of unanimity games are cohesive**, as superadditive games. -/
theorem isCohesive_sum_smul_unanimity [Fintype Player] (s : Finset (Finset Player))
    (c : Finset Player → ℝ) (hc : ∀ T ∈ s, 0 ≤ c T) :
    IsCohesive (∑ T ∈ s, c T • unanimity T) :=
  (isSuperadditive_sum_smul_unanimity s c hc).isCohesive

end MathlibExt.GameTheory.ShapleyValue
