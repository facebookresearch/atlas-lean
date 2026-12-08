/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AdditiveGames
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted

-- Two partners who earn `3` and `-1` alone and `2` together form an additive game.
open Classical in
private noncomputable def partners : CoopGame (Fin 2) where
  charFun S := (if 0 ∈ S then 3 else 0) + (if 1 ∈ S then -1 else 0)
  empty := by simp

private theorem partners_isAdditive : IsAdditive partners := by
  rw [isAdditive_iff_charFun_union]
  intro S T hST
  have hdisj (i : Fin 2) : ¬ (i ∈ S ∧ i ∈ T) := fun h => Finset.disjoint_left.mp hST h.1 h.2
  have h0 := hdisj 0
  have h1 := hdisj 1
  by_cases a0 : (0 : Fin 2) ∈ S <;> by_cases b0 : (0 : Fin 2) ∈ T <;>
    by_cases a1 : (1 : Fin 2) ∈ S <;> by_cases b1 : (1 : Fin 2) ∈ T <;>
    simp_all [partners]
  norm_num

-- Additivity gives cohesion with equality: the singleton partition sums to `v(N) = 2`.
example : IsCohesive partners := partners_isAdditive.isCohesive

-- Adding the second partner lowers the worth, and the game is not monotone.
example : partners.charFun Set.univ - partners.charFun {0} = -1 ∧
    partners.charFun Set.univ < partners.charFun {0} := by
  norm_num [partners]

-- Proposition 1.4(iii) on the partners: player `1` has standalone worth `-1`, so the additive game
-- is not monotone.
example : ¬ Monotone partners.charFun := by
  rw [partners_isAdditive.monotone_iff]
  intro h
  have := h 1
  norm_num [partners] at this

-- Client: an additive game with nonnegative standalone worths never loses worth as a coalition
-- grows, on any finite player type.
example {P : Type*} [Finite P] (v : CoopGame P) (hv : IsAdditive v) (h : ∀ i, 0 ≤ v.charFun {i})
    {S T : Set P} (hST : S ⊆ T) : v.charFun S ≤ v.charFun T :=
  (hv.monotone_iff.mpr h) hST

-- A game that is cohesive but not superadditive (`v({0}) + v({1}) = 2 > 1 = v({0, 1})`).
open Classical in
private noncomputable def cohesiveOnly : CoopGame (Fin 3) where
  charFun S := if 2 ∈ S then (if 0 ∈ S ∧ 1 ∈ S then 2 else 0)
    else if 0 ∈ S ∨ 1 ∈ S then 1 else 0
  empty := by simp

-- The additive game counting the members `0` and `1`.
open Classical in
private noncomputable def countFirstTwo : CoopGame (Fin 3) where
  charFun S := (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0)
  empty := by simp

private theorem countFirstTwo_isAdditive : IsAdditive countFirstTwo := by
  rw [isAdditive_iff_charFun_union]
  intro S T hST
  have hdisj (i : Fin 3) : ¬ (i ∈ S ∧ i ∈ T) := fun h => Finset.disjoint_left.mp hST h.1 h.2
  have h0 := hdisj 0
  have h1 := hdisj 1
  by_cases a0 : (0 : Fin 3) ∈ S <;> by_cases b0 : (0 : Fin 3) ∈ T <;>
    by_cases a1 : (1 : Fin 3) ∈ S <;> by_cases b1 : (1 : Fin 3) ∈ T <;>
    simp_all [countFirstTwo]

-- The counting game is additive with standalone worths `1, 1, 0`, hence monotone.
example : Monotone countFirstTwo.charFun := by
  rw [countFirstTwo_isAdditive.monotone_iff]
  intro i
  fin_cases i <;> norm_num [countFirstTwo]

private theorem cohesiveOnly_le (S : Set (Fin 3)) :
    cohesiveOnly.charFun S ≤ countFirstTwo.charFun S := by
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> simp [cohesiveOnly, countFirstTwo, h0, h1, h2]
  norm_num

example : IsCohesive cohesiveOnly ∧ ¬ IsSuperadditive cohesiveOnly := by
  constructor
  · intro P
    calc ∑ S ∈ P.parts, cohesiveOnly.charFun (S : Set (Fin 3))
        ≤ ∑ S ∈ P.parts, countFirstTwo.charFun (S : Set (Fin 3)) :=
          Finset.sum_le_sum fun S _ => cohesiveOnly_le S
      _ = countFirstTwo.charFun ↑(univ : Finset (Fin 3)) :=
          countFirstTwo_isAdditive.sum_parts_eq P
      _ = cohesiveOnly.charFun Set.univ := by norm_num [countFirstTwo, cohesiveOnly]
  · intro h
    have := h {0} {1} (by decide)
    norm_num [cohesiveOnly] at this

-- A superadditive game: the grand coalition of two players earns `1`, nothing else earns.
open Classical in
private noncomputable def jointVenture : CoopGame (Fin 2) where
  charFun S := if 0 ∈ S ∧ 1 ∈ S then 1 else 0
  empty := by simp

private theorem jointVenture_isSuperadditive : IsSuperadditive jointVenture := by
  intro S T hST
  have hdisj (i : Fin 2) : ¬ (i ∈ S ∧ i ∈ T) := fun h => Finset.disjoint_left.mp hST h.1 h.2
  have h0 := hdisj 0
  have h1 := hdisj 1
  by_cases a0 : (0 : Fin 2) ∈ S <;> by_cases b0 : (0 : Fin 2) ∈ T <;>
    by_cases a1 : (1 : Fin 2) ∈ S <;> by_cases b1 : (1 : Fin 2) ∈ T <;>
    simp_all [jointVenture]

-- Client: a superadditive game is cohesive, so the standalone worths fit into `v(N)`.
example : ∑ i, jointVenture.charFun {i} ≤ jointVenture.charFun Set.univ :=
  jointVenture_isSuperadditive.isCohesive.sum_charFun_singleton_le

-- The three-player majority game is zero-sum and not additive, so its core is empty
-- (Osborne and Rubinstein, Exercise 261.2).
open Classical in
private noncomputable def majority : CoopGame (Fin 3) where
  charFun S := if 2 ≤ S.ncard then 1 else 0
  empty := by simp

private theorem majority_coe (S : Finset (Fin 3)) :
    majority.charFun (S : Set (Fin 3)) = if 2 ≤ S.card then 1 else 0 := by
  simp [majority, Set.ncard_coe_finset]

private theorem majority_univ : majority.charFun Set.univ = 1 := by
  simp [majority, Set.ncard_univ]

private theorem majority_zeroSum (S : Finset (Fin 3)) :
    majority.charFun (S : Set (Fin 3)) + majority.charFun ↑(univ \ S) =
      majority.charFun Set.univ := by
  rw [majority_coe, majority_coe, majority_univ, Finset.card_univ_sdiff,
    Fintype.card_fin]
  have hS : S.card ≤ 3 := by simpa using S.card_le_univ
  interval_cases h : S.card <;> norm_num

private theorem majority_not_isAdditive : ¬ IsAdditive majority := by
  rw [isAdditive_iff_charFun_union]
  intro h
  have := h {0} {1} (by decide)
  rw [majority_coe, majority_coe, majority_coe] at this
  norm_num [show ({0} ∪ {1} : Finset (Fin 3)).card = 2 by decide] at this

example : ¬ ∃ x, IsCoreAllocation majority x :=
  not_exists_isCoreAllocation_of_zeroSum majority_zeroSum majority_not_isAdditive

-- An additive game is zero-sum, so the hypothesis "not additive" is what empties the core:
-- here the core allocation `(3, -1)` is exact on every coalition.
example : IsCoreAllocation partners (fun i => if i = 0 then 3 else -1) ∧
    ∀ S : Finset (Fin 2), partners.charFun (S : Set (Fin 2)) =
      ∑ i ∈ S, (if i = 0 then (3 : ℝ) else -1) := by
  obtain ⟨a, ha⟩ := partners_isAdditive
  have hzs (S : Finset (Fin 2)) :
      partners.charFun (S : Set (Fin 2)) + partners.charFun ↑(univ \ S) =
        partners.charFun Set.univ := by
    rw [← Finset.coe_univ, ha, ha, ha, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hx : IsCoreAllocation partners (fun i => if i = 0 then 3 else -1) := by
    refine ⟨by norm_num [partners, Fin.sum_univ_two], fun S => ?_⟩
    obtain ⟨b, hb⟩ := partners_isAdditive
    have := isAdditive_iff_charFun_eq_sum_singleton.mp ⟨b, hb⟩ S
    rw [this]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    fin_cases i <;> norm_num [partners]
  exact ⟨hx, hx.charFun_eq_sum_of_zeroSum hzs⟩

-- With no players every game is additive and cohesive.
example (v : CoopGame (Fin 0)) : IsAdditive v ∧ IsCohesive v := by
  have hv : IsAdditive v := ⟨0, fun S => by simp [Subsingleton.elim S ∅, v.empty]⟩
  exact ⟨hv, hv.isCohesive⟩

-- On the infinite player set `ℕ`, finite coalitions are worth `0` and infinite ones `-1`.
open Classical in
private noncomputable def finiteZero : CoopGame ℕ where
  charFun S := if S.Finite then 0 else -1
  empty := by simp

-- The game is additive with all amounts `0`: additivity constrains only finite coalitions.
private theorem finiteZero_isAdditive : IsAdditive finiteZero :=
  ⟨0, fun S => by simp [finiteZero, S.finite_toSet]⟩

-- Every standalone worth is `0`, so the game agrees with the zero game on every finite coalition,
-- yet it is not the zero game and not monotone (`v(∅) = 0 > -1 = v(ℕ)`): the singletons determine
-- only the finite coalitions, and the conclusion of `IsAdditive.monotone_iff` fails for this game
-- on an infinite player set.
example : IsAdditive finiteZero ∧ (∀ i, finiteZero.charFun {i} = 0) ∧
    ¬ Monotone finiteZero.charFun ∧ finiteZero ≠ 0 := by
  have hinf : ¬ (Set.univ : Set ℕ).Finite := Set.infinite_univ
  refine ⟨finiteZero_isAdditive, fun i => by simp [finiteZero], fun hm => ?_, fun h => ?_⟩
  · have := hm (Set.empty_subset Set.univ)
    simp [finiteZero, hinf] at this
    norm_num at this
  · have := congrArg (fun v : CoopGame ℕ => v.charFun Set.univ) h
    simp [finiteZero, hinf, charFun_zero] at this
