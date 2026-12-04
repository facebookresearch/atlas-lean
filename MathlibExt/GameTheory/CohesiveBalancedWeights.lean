/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.IntegralBalancedWeights
public import MathlibExt.GameTheory.ShapleyValueAxioms

/-!
# Cohesion is balancedness restricted to integral weights

A game is cohesive when no partition of the players earns more than the grand coalition. Integral
balanced weights are exactly the indicators of the partitions of the players
(`ApproximateCore.isIntegralBalancedWeights_iff_exists_finpartition`), and the weighted worth of
such an indicator is the total worth of the partition's parts. So a game is cohesive exactly when
the balancedness inequality `∑_S λ_S v(S) ≤ v(N)` holds for every integral balanced family. In
particular every balanced game is cohesive, since balancedness asks for the inequality over all
balanced families.

## Main results

* `ShapleyValue.isCohesive_iff_forall_isIntegralBalancedWeights`: cohesion is the balancedness
  inequality for integral balanced weights.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), Definition 258.1
  (cohesive games) and §13.3, pp. 262–263 (balanced collections of weights).
* Kamal Jain and Mohammad Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge
  University Press (2007), pp. 385–410, Definition 15.5 and (15.2).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ShapleyValue

open Finset ApproximateCore

variable {Player : Type*} [Fintype Player] [DecidableEq Player]

/-- The weighted worth of the indicator of a partition is the total worth of its parts. -/
private theorem sum_indicator_mul_charFun (v : CoopGame Player)
    (P : Finpartition (univ : Finset Player)) :
    ∑ S : Finset Player, (if S ∈ P.parts then (1 : ℝ) else 0) * v.charFun (S : Set Player) =
      ∑ S ∈ P.parts, v.charFun (S : Set Player) := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Cohesion is balancedness for integral weights.** A game on a finite player type is cohesive
(Osborne and Rubinstein 1994, Definition 258.1) exactly when `∑_S λ_S v(S) ≤ v(N)` for every
collection of integral balanced weights `λ` (weights `0` or `1` on nonempty coalitions covering
every player once). The integral balanced weights are the indicators of the partitions of the
players, and the weighted worth of an indicator is the total worth of the partition's parts. -/
theorem isCohesive_iff_forall_isIntegralBalancedWeights (v : CoopGame Player) :
    IsCohesive v ↔ ∀ w : Finset Player → ℝ, IsIntegralBalancedWeights w →
      ∑ S : Finset Player, w S * v.charFun (S : Set Player) ≤ v.charFun Set.univ := by
  constructor
  · intro hv w hw
    obtain ⟨P, hP⟩ := isIntegralBalancedWeights_iff_exists_finpartition.mp hw
    simp only [hP]
    rw [sum_indicator_mul_charFun]
    exact hv P
  · intro h P
    have := h _ (isIntegralBalancedWeights_iff_exists_finpartition.mpr ⟨P, fun _ => rfl⟩)
    rwa [sum_indicator_mul_charFun] at this

end MathlibExt.GameTheory.ShapleyValue
