/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCore
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Balanced weights are at most one, and integral ones are partitions

A balanced collection of weights gives every nonempty coalition weight at most `1`: the
coalition has a member, whose coverage equation already sums to `1`. A collection of weights
taking only the values `0` and `1` is balanced exactly when the coalitions of weight `1` form a
partition of the players. Partitions, rather than arbitrary balanced families, are therefore the
`0/1` points of the balanced polytope.

## Main results

* `ApproximateCore.IsBalancedWeights.le_one`: a nonempty coalition has weight at most `1`.
* `ApproximateCore.isBalancedWeights_iff_of_zero_or_one`: `0/1` weights are balanced iff the
  coalitions of weight `1` are the parts of a partition of the players.
* `ApproximateCore.isIntegralBalancedWeights_iff_exists_finpartition`: integral balanced weights
  are exactly the indicators of the partitions of the players.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), §13.3,
  pp. 262–263 (balanced collections of weights, with each weight in `[0, 1]`).
* Kamal Jain and Mohammad Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge
  University Press (2007), pp. 385–410, Definition 15.5 and (15.2).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ApproximateCore

open Finset

variable {Agent : Type*} [Fintype Agent] [DecidableEq Agent]

/-- **Balanced weights of nonempty coalitions are at most one.** In a balanced collection of
weights every nonempty coalition `S` has weight at most `1`: for a member `j ∈ S`, the weight of
`S` is one of the nonnegative terms of the coverage sum of `j`, which is `1`. Osborne and
Rubinstein (1994, p. 262) take the weights in `[0, 1]`; the upper bound is automatic. -/
theorem IsBalancedWeights.le_one {w : Finset Agent → ℝ} (hw : IsBalancedWeights w)
    {S : Finset Agent} (hS : S.Nonempty) : w S ≤ 1 := by
  obtain ⟨j, hj⟩ := hS
  rw [← hw.coverage j]
  exact Finset.single_le_sum (fun T _ => hw.nonneg T) (Finset.mem_filter.mpr ⟨mem_univ S, hj⟩)

/-- The parts of a partition of the players that contain a given player: exactly one. -/
private theorem card_filter_mem_parts (P : Finpartition (univ : Finset Agent)) (i : Agent) :
    (P.parts.filter (i ∈ ·)).card = 1 := by
  obtain ⟨t, ⟨ht, hit⟩, huniq⟩ := P.existsUnique_mem (mem_univ i)
  rw [Finset.card_eq_one]
  refine ⟨t, Finset.ext fun u => ?_⟩
  simp only [mem_filter, mem_singleton]
  exact ⟨fun hu => huniq u hu, by rintro rfl; exact ⟨ht, hit⟩⟩

/-- **Zero-one weights are balanced exactly when their support partitions the players**
(Osborne and Rubinstein 1994, §13.3, pp. 262–263). If every weight is `0` or `1`, the weights are
balanced iff the coalitions of weight `1` are the parts of a partition of the players: they are
nonempty, pairwise disjoint and cover every player. With no players, the only such weights are
zero everywhere, and the empty partition has no parts. -/
theorem isBalancedWeights_iff_of_zero_or_one {w : Finset Agent → ℝ}
    (h01 : ∀ S, w S = 0 ∨ w S = 1) :
    IsBalancedWeights w ↔
      ∃ P : Finpartition (univ : Finset Agent), P.parts = univ.filter (fun S => w S = 1) := by
  have hind (S : Finset Agent) : w S = if w S = 1 then 1 else 0 := by
    rcases h01 S with h | h <;> simp [h]
  constructor
  · intro hw
    have hcover (i : Agent) : ∃! t, t ∈ univ.filter (fun S => w S = 1) ∧ i ∈ t := by
      have hcard : ((univ.filter (i ∈ ·)).filter (fun S => w S = 1)).card = 1 := by
        have h : (((univ.filter (i ∈ ·)).filter (fun S => w S = 1)).card : ℝ) = 1 :=
          calc _ = ∑ S ∈ univ.filter (i ∈ ·), (if w S = 1 then (1 : ℝ) else 0) := by
                rw [Finset.sum_boole]
            _ = ∑ S ∈ univ.filter (i ∈ ·), w S := Finset.sum_congr rfl fun S _ => (hind S).symm
            _ = 1 := hw.coverage i
        exact_mod_cast h
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard
      have hmem (u : Finset Agent) : u ∈ univ.filter (fun S => w S = 1) ∧ i ∈ u ↔ u = t := by
        rw [← Finset.mem_singleton, ← ht]
        simp [and_comm]
      exact ⟨t, (hmem t).mpr rfl, fun u hu => (hmem u).mp hu⟩
    refine ⟨Finpartition.ofExistsUnique _ (fun _ _ => subset_univ _) (fun i _ => hcover i) ?_,
      rfl⟩
    simp [hw.empty]
  · rintro ⟨P, hP⟩
    have hw : w = fun S => if S ∈ P.parts then 1 else 0 := by
      funext S
      rw [hP, hind S]
      simp
    rw [hw]
    exact isBalancedWeights_indicator P.empty_notMem_parts (card_filter_mem_parts P)

/-- **Integral balanced weights are the partitions of the players** (Osborne and Rubinstein
1994, §13.3, pp. 262–263; Jain and Mahdian 2007, (15.2)). Weights are integral balanced exactly
when they are the indicator of the parts of a partition of the players: weight `1` on each part
and `0` on every other coalition, the empty one included. -/
theorem isIntegralBalancedWeights_iff_exists_finpartition {w : Finset Agent → ℝ} :
    IsIntegralBalancedWeights w ↔
      ∃ P : Finpartition (univ : Finset Agent), ∀ S, w S = if S ∈ P.parts then 1 else 0 := by
  constructor
  · intro hw
    obtain ⟨P, hP⟩ := (isBalancedWeights_iff_of_zero_or_one hw.zeroOrOne).mp hw.toIsBalancedWeights
    refine ⟨P, fun S => ?_⟩
    rw [hP]
    rcases hw.zeroOrOne S with h | h <;> simp [h]
  · rintro ⟨P, hP⟩
    have hw : w = fun S => if S ∈ P.parts then 1 else 0 := funext hP
    refine ⟨?_, fun S => ?_⟩
    · rw [hw]
      exact isBalancedWeights_indicator P.empty_notMem_parts (card_filter_mem_parts P)
    · rw [hP S]
      split <;> simp

end MathlibExt.GameTheory.ApproximateCore
