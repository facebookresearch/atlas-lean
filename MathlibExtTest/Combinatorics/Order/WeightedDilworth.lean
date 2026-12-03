/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Order.WeightedDilworthFence
import Mathlib.Algebra.BigOperators.Fin

/-! Boundary cases and witnesses for weighted chain partition duality. -/

public section

namespace WeightedDilworth

open MathlibExt.Combinatorics.Order.DilworthWanted

-- The empty partition and the empty tower both have value zero, even for nonzero weights.
example (f : Empty → ℕ) : ∃ (P : ChainPartition Empty 0) (T : Tower Empty),
    P.price f = 0 ∧ T.value f = 0 := by
  obtain ⟨A, _, hw⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := Empty)
  have zero : maxAntichainSize Empty = 0 := by
    rw [← hw, Finset.eq_empty_of_isEmpty A, Finset.card_empty]
  obtain ⟨P, T, heq⟩ := exists_equal_price f (fun {x} => x.elim)
  have p0 : P.price f = 0 := by
    unfold ChainPartition.price
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    omega
  exact ⟨zero ▸ P, T, by simp [ChainPartition.price], heq ▸ p0⟩

-- Unit weights count a three-point chain as one block, not three points.
private def oneBlock : ChainPartition (Fin 3) 1 where
  label _ := 0
  onto := by intro i; exact ⟨0, Subsingleton.elim _ _⟩
  comparable x y _ := le_total x y

example : oneBlock.price (fun _ => 1) = 1 := oneBlock.price_one

-- This heavy middle vertex violates monotonicity, but weak duality still applies;
-- the only block costs 7, and the best one-element antichain has value 7 as well.
private def peak (x : Fin 3) : ℕ := if x = 1 then 7 else 0

example : ¬ Monotone peak := fun h => absurd (h (show (1 : Fin 3) ≤ 2 by decide)) (by decide)

example (T : Tower (Fin 3)) : T.value peak ≤ 7 := by
  have hp : oneBlock.price peak = 7 := by decide
  exact (value_le_price T oneBlock peak).trans_eq hp

example : floorWeight peak {1} = 7 := by decide

-- On the fence, the full range of partitions and towers is separated by a strict gap.
theorem fence_gap_two_three : (∃ P : ChainPartition Fence 2, P.price (Fence.weight 2 3) = 6) ∧
    (∃ T : Tower Fence, T.value (Fence.weight 2 3) = 5) ∧
    ∀ {n} (Q : ChainPartition Fence n) (U : Tower Fence), U.value (Fence.weight 2 3) <
      Q.price (Fence.weight 2 3) := by
  obtain ⟨P, T, hP, hT, lower, upper, gap⟩ := Fence.strict_gap (z := 2) (Z := 3) (by decide)
    (by decide)
  exact ⟨⟨P, hP⟩, ⟨T, hT⟩, fun Q U => (upper U).trans_lt (gap.trans_le (lower Q))⟩

-- A monotone assignment on the branching fence uses two blocks and has common optimum 5.
private def rising : Fence → ℕ
  | .a => 0
  | .b => 1
  | .ab => 3
  | .bc => 2

example : ∃ (P : ChainPartition Fence (maxAntichainSize Fence)) (T : Tower Fence),
    maxAntichainSize Fence = 2 ∧ P.price rising = 5 ∧ T.value rising = 5 := by
  have mono : Monotone rising := by
    change ∀ (x y : Fence), x ≤ y → rising x ≤ rising y
    decide
  let Q : ChainPartition Fence 2 :=
    { label := fun x => match x with | .a | .ab => 0 | .b | .bc => 1
      onto := by decide
      comparable := by decide }
  have price : Q.price rising = 5 := by decide
  have anti : IsAntichain (· ≤ ·) (({Fence.ab, Fence.bc} : Finset Fence) : Set Fence) := by
    change ∀ x ∈ ({Fence.ab, Fence.bc} : Finset Fence), ∀ y ∈ ({Fence.ab, Fence.bc} : Finset Fence),
      x ≠ y → ¬ x ≤ y
    decide
  obtain ⟨P, T, hPT, lb, ub⟩ := exists_optimal_pair rising mono
  have hw : maxAntichainSize Fence = 2 := le_antisymm (lb Q).2 (by
    simpa using card_le_maxAntichainSize anti)
  let L (j : Fin 2) : Finset Fence := if j = 0 then {Fence.ab} else {Fence.ab, Fence.bc}
  let U : Tower Fence :=
    { level := fun i => L (Fin.cast hw i)
      anti := fun i => (show ∀ j : Fin 2, ∀ x ∈ L j, ∀ y ∈ L j, x ≠ y → ¬ x ≤ y by decide) _
      size := fun i => (show ∀ j : Fin 2, (L j).card = j.val + 1 by decide) (Fin.cast hw i) }
  have value : U.value rising = 5 := by
    unfold Tower.value
    rw [← (finCongr hw.symm).sum_comp (fun i => floorWeight rising (U.level i)), Fin.sum_univ_two]
    change floorWeight rising {Fence.ab} + floorWeight rising {Fence.ab, Fence.bc} = 5
    decide
  exact ⟨P, T, hw, le_antisymm ((lb Q).1.trans_eq price) (value ▸ (ub U).trans_eq hPT.symm),
    le_antisymm (hPT ▸ (lb Q).1.trans_eq price) (value ▸ ub U)⟩

-- Reachability includes a two-arc path even when the adjacent-vertex relation does not.
private def arc (x y : Fin 3) : Prop := y.val = x.val + 1

private theorem rises {x y : Fin 3} (hp : Relation.TransGen arc x y) : x.val < y.val := by
  induction hp with
  | single h => exact h ▸ Nat.lt_succ_self _
  | tail _ h ih => exact ih.trans (h ▸ Nat.lt_succ_self _)

example : (reachabilityOrder arc (fun _ h => Nat.lt_irrefl _ (rises h))).le 0 2 := by
  exact (Relation.ReflTransGen.single (show arc 0 1 from rfl)).tail
    (show arc 1 2 from rfl)

end WeightedDilworth
