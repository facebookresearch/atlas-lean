/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyRandomOrder
public import MathlibExt.GameTheory.BondarevaShapley
public import MathlibExt.Combinatorics.SetFunction.Supermodular
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Convex coalitional games: marginal vectors and the Shapley value are in the core

A transferable-utility game `v` is *convex* when `v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)` for all
coalitions `S` and `T` (Osborne and Rubinstein, *A Course in Game Theory* (1994), Exercise 260.4).
On a finite player type this is equivalent to increasing marginal contributions, which is
`MetaMathlibExt.SetFunction.IsSupermodularOn v.charFun Set.univ`. For such a game, the marginal
vector of every order of arrival is a core allocation (Exercise 260.4), and so is its average
over all orders, the Shapley value (Exercise 295.5). Neither result needs `v` to be monotone or
superadditive beyond convexity.

## Main definitions

* `CoopGame.IsConvex`: the lattice inequality for every pair of coalitions.

## Main results

* `CoopGame.isConvex_iff_isSupermodularOn`: convexity is supermodularity on all coalitions.
* `CoopGame.worth_le_sum_marginalVector`: for a supermodular game, every coalition receives at
  least its worth in every marginal vector.
* `CoopGame.IsConvex.isCoreAllocation_marginalVector`: every marginal vector is in the core.
* `CoopGame.IsConvex.isCoreAllocation_shapleyFormula`: the Shapley value is in the core.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Exercise 260.4 (convex games; marginal vectors in the core) and Exercise 295.5 (the Shapley
  value of a convex game is in the core).
* Kamal Jain and Mohammad Mahdian, “Cost Sharing,” in *Algorithmic Game Theory*, Cambridge
  University Press (2007), §15.6.1, pp. 403–404 (the Shapley value as an average of marginal
  vectors, in the cost orientation).
-/

namespace MathlibExt.GameTheory.ShapleyValue

open Finset MetaMathlibExt.SetFunction MathlibExt.GameTheory.BondarevaShapleyWanted

namespace CoopGame

variable {Player : Type*}

/-- **Convex game.** A cooperative game `v` is convex if
`v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)` for all coalitions `S` and `T` (Osborne and Rubinstein,
*A Course in Game Theory* (1994), Exercise 260.4). -/
@[expose] public def IsConvex (v : CoopGame Player) : Prop :=
  ∀ S T : Set Player, v.charFun S + v.charFun T ≤ v.charFun (S ∪ T) + v.charFun (S ∩ T)

/-- **Convex games have increasing marginal contributions.** If `v` is convex, then
`v(P₁ ∪ {e}) - v(P₁) ≤ v(P₂ ∪ {e}) - v(P₂)` whenever `P₁ ⊆ P₂` and `e ∉ P₂`. -/
public theorem IsConvex.isSupermodularOn {v : CoopGame Player} (hv : v.IsConvex) :
    IsSupermodularOn v.charFun Set.univ := by
  intro P₁ P₂ e h₁ _ _ he₂
  have h := hv (insert e P₁) P₂
  have hu : insert e P₁ ∪ P₂ = insert e P₂ := by
    rw [Set.insert_union, Set.union_eq_right.mpr h₁]
  have hi : insert e P₁ ∩ P₂ = P₁ := by
    rw [Set.insert_inter_of_notMem he₂, Set.inter_eq_left.mpr h₁]
  rw [hu, hi] at h
  linarith

-- Adding the same new players to a smaller coalition gains at most as much.
private theorem gain_le_of_isSupermodularOn {v : CoopGame Player}
    (hv : IsSupermodularOn v.charFun Set.univ) {A S : Set Player} (hA : A ⊆ S) :
    ∀ D : Finset Player, Disjoint (D : Set Player) S →
      v.charFun (A ∪ D) - v.charFun A ≤ v.charFun (S ∪ D) - v.charFun S := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | insert d D hd ih =>
    intro hdis
    rw [coe_insert, Set.disjoint_insert_left] at hdis
    have hstep := hv (Set.union_subset_union_left (D : Set Player) hA) (Set.subset_univ _)
      (Set.mem_univ d) (by simp [hdis.1, hd])
    have hih := ih hdis.2
    rw [coe_insert, Set.union_insert, Set.union_insert]
    linarith

/-- **Increasing marginal contributions make a game convex.** On a finite player type, if `v`
has increasing marginal contributions, then `v` is convex. -/
public theorem isConvex_of_isSupermodularOn [Finite Player] {v : CoopGame Player}
    (hv : IsSupermodularOn v.charFun Set.univ) : v.IsConvex := by
  intro S T
  have hfin := Set.toFinite (T \ S)
  have h := gain_le_of_isSupermodularOn hv (Set.inter_subset_left : S ∩ T ⊆ S) hfin.toFinset
    (by rw [hfin.coe_toFinset]; exact Set.disjoint_sdiff_left)
  have hT : S ∩ T ∪ T \ S = T := by rw [Set.inter_comm]; exact Set.inter_union_sdiff T S
  rw [hfin.coe_toFinset, Set.union_sdiff_self, hT] at h
  linarith

/-- **Convexity is supermodularity.** On a finite player type, the lattice inequality
`v(S) + v(T) ≤ v(S ∪ T) + v(S ∩ T)` of Osborne and Rubinstein (1994), Exercise 260.4, holds for
all coalitions exactly when the marginal contribution of every player is increasing in the
coalition it joins. -/
public theorem isConvex_iff_isSupermodularOn [Finite Player] {v : CoopGame Player} :
    v.IsConvex ↔ IsSupermodularOn v.charFun Set.univ :=
  ⟨IsConvex.isSupermodularOn, isConvex_of_isSupermodularOn⟩

variable [Fintype Player] [DecidableEq Player]

/-- **Supermodular worths are covered by every marginal vector.** If `v` has increasing marginal
contributions, then for every order `e` and every coalition `S`, the marginal contributions of
the members of `S` add up to at least `v(S)`. Each member's contribution to its predecessors in
`e` is at least its contribution to its predecessors within `S`, and the latter telescope to
`v(S)`. No monotonicity of `v` is needed. -/
public theorem worth_le_sum_marginalVector {v : CoopGame Player}
    (hv : IsSupermodularOn v.charFun Set.univ) (e : Fin (Fintype.card Player) ≃ Player)
    (S : Finset Player) : v.charFun ↑S ≤ ∑ i ∈ S, marginalVector v e i := by
  have key : ∀ k ≤ Fintype.card Player,
      v.charFun ↑(S ∩ orderPrefix e k) ≤ ∑ i ∈ S ∩ orderPrefix e k, marginalVector v e i := by
    intro k hk
    induction k with
    | zero => simp [orderPrefix_zero, v.empty]
    | succ k ih =>
      let r : Fin (Fintype.card Player) := ⟨k, hk⟩
      have hnot : e r ∉ orderPrefix e k := by simp [mem_orderPrefix, r]
      have hpred : predecessors e (e r) = orderPrefix e k := by
        simp [predecessors_eq_orderPrefix, r]
      have ih := ih (Nat.le_of_succ_le hk)
      have hsucc : orderPrefix e (k + 1) = insert (e r) (orderPrefix e k) := orderPrefix_succ e r
      rw [hsucc]
      by_cases hS : e r ∈ S
      · rw [inter_insert_of_mem hS, sum_insert (fun h => hnot (mem_inter.mp h).2)]
        have hstep := hv (P₁ := ↑(S ∩ orderPrefix e k)) (P₂ := ↑(orderPrefix e k))
          (coe_subset.mpr inter_subset_right) (Set.subset_univ _) (Set.mem_univ (e r))
          (by simpa using hnot)
        rw [marginalVector, hpred]
        rw [← coe_insert, ← coe_insert] at hstep
        linarith
      · rwa [inter_insert_of_notMem hS]
  simpa [orderPrefix_of_card_le e le_rfl] using key _ le_rfl

/-- **Marginal vectors of supermodular games are in the core.** If `v` has increasing marginal
contributions, then the marginal vector of every order is a core allocation. -/
public theorem isCoreAllocation_marginalVector_of_isSupermodularOn {v : CoopGame Player}
    (hv : IsSupermodularOn v.charFun Set.univ) (e : Fin (Fintype.card Player) ≃ Player) :
    IsCoreAllocation v (marginalVector v e) :=
  ⟨sum_marginalVector v e, worth_le_sum_marginalVector hv e⟩

/-- **Marginal vectors of convex games are in the core.** If `v` is convex, then for every
order of arrival `e`, the payoff vector giving each player its marginal contribution to its
predecessors in `e` is a core allocation (Osborne and Rubinstein, *A Course in Game Theory*
(1994), Exercise 260.4). -/
public theorem IsConvex.isCoreAllocation_marginalVector {v : CoopGame Player}
    (hv : v.IsConvex) (e : Fin (Fintype.card Player) ≃ Player) :
    IsCoreAllocation v (marginalVector v e) :=
  isCoreAllocation_marginalVector_of_isSupermodularOn hv.isSupermodularOn e

/-- **The Shapley value of a supermodular game is in the core.** If `v` has increasing marginal
contributions, then the Shapley value, the average of the marginal vectors over all orders, is a
core allocation. -/
public theorem isCoreAllocation_shapleyFormula_of_isSupermodularOn {v : CoopGame Player}
    (hv : IsSupermodularOn v.charFun Set.univ) : IsCoreAllocation v (shapleyFormula v) := by
  refine ⟨shapleyFormula_isEfficient v, fun S => ?_⟩
  have hcard : (Fintype.card (Fin (Fintype.card Player) ≃ Player) : ℝ) =
      (Fintype.card Player).factorial := by
    rw [Fintype.card_equiv ((Fintype.equivFin Player).symm), Fintype.card_fin]
  have hpos : (0 : ℝ) < (Fintype.card Player).factorial := by positivity
  simp_rw [shapleyFormula_eq_average_marginalVector, ← sum_div]
  rw [le_div_iff₀ hpos, sum_comm, ← hcard, mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun e _ => worth_le_sum_marginalVector hv e S

/-- **The Shapley value of a convex game is in the core** (Osborne and Rubinstein, *A Course in
Game Theory* (1994), Exercise 295.5). It averages the marginal vectors, each of which is in the
core by `IsConvex.isCoreAllocation_marginalVector`, and the core is convex. -/
public theorem IsConvex.isCoreAllocation_shapleyFormula {v : CoopGame Player}
    (hv : v.IsConvex) : IsCoreAllocation v (shapleyFormula v) :=
  isCoreAllocation_shapleyFormula_of_isSupermodularOn hv.isSupermodularOn

end CoopGame

end MathlibExt.GameTheory.ShapleyValue
