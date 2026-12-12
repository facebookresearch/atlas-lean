/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CommutingSquareZeroFactorCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module LinearMap

namespace SquareZeroCountTest

private abbrev Has {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : End K V) (k : ℕ) :=
  ∃ L : List (End K V), L.length = k ∧ L.Pairwise Commute ∧ (∀ B ∈ L, B ^ 2 = 0) ∧ L.prod = T

-- Move the first vector coordinate to the last and annihilate the others. It has rank r over K.
private abbrev Space (K : Type*) (n r : ℕ) := Fin (n + 2) → Fin r → K
private def shift (K : Type*) [Field K] (n r : ℕ) : End K (Space K n r) :=
  single K (fun _ : Fin (n + 2) => Fin r → K) (Fin.last (n + 1)) ∘ₗ proj 0

private lemma shift_rank (K : Type*) [Field K] (n r : ℕ) :
    finrank K (range (shift K n r)) = r := by
  let f := single K (fun _ : Fin (n + 2) => Fin r → K) (Fin.last (n + 1))
  have hf : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h (Fin.last (n + 1))
  have honto : Function.Surjective (proj 0 : Space K n r →ₗ[K] (Fin r → K)) :=
    fun a => ⟨fun _ => a, rfl⟩
  change finrank K (range (f.comp _)) = r
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr honto), finrank_range_of_inj hf]
  simp

private lemma shift_sq (K : Type*) [Field K] (n r : ℕ) : (shift K n r) ^ 2 = 0 := by
  have h : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  rw [pow_two]; apply LinearMap.ext; intro x
  change (single K (fun _ : Fin (n + 2) => Fin r → K) (Fin.last (n + 1)))
    ((shift K n r x) 0) = 0
  have hz : (shift K n r x) 0 = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Fin (n + 2) => Fin r → K) h (x 0)
  rw [hz, map_zero]

private lemma shift_iff (K : Type*) [Field K] (n r k : ℕ) (hk : 0 < k) :
    Has (shift K n r) k ↔ 2 ^ k * r ≤ (n + 2) * r := by
  unfold Has
  rw [(shift K n r).exists_list_commuting_squareZero_prod_iff k hk]
  simp [Space, shift_sq, shift_rank, Module.finrank_pi_fintype]

-- Three factors require eight dimensions per unit of rank, not merely a square-zero target.
example : Has (shift (ZMod 2) 6 1) 3 ∧ ¬ Has (shift (ZMod 2) 5 1) 3 := by
  rw [shift_iff _ _ _ _ (by decide), shift_iff _ _ _ _ (by decide)]; decide

-- A rank-two target in dimension sixteen admits three factors, not four.
example : Has (shift ℚ 6 2) 3 ∧ ¬ Has (shift ℚ 6 2) 4 := by
  rw [shift_iff _ _ _ _ (by decide), shift_iff _ _ _ _ (by decide)]; decide

-- A nonzero square-zero map on the plane has exactly one possible positive factor count.
example : Has (shift ℚ 0 1) 1 ∧ ¬ Has (shift ℚ 0 1) 2 := by
  rw [shift_iff _ _ _ _ (by decide), shift_iff _ _ _ _ (by decide)]; decide

-- The maximal count uses the floor: for rank one in dimension fifteen it is three, not four.
example : IsGreatest {k : ℕ | 0 < k ∧ Has (shift ℚ 13 1) k} 3 := by
  have hn : shift ℚ 13 1 ≠ 0 := by
    intro h
    have hr := shift_rank ℚ 13 1
    rw [h, range_zero, finrank_bot] at hr
    exact Nat.zero_ne_one hr
  have h := Module.End.isGreatest_commuting_squareZero_factor_count hn (shift_sq ℚ 13 1)
  simpa [Space, Has, shift_rank, Module.finrank_pi_fintype, show Nat.log 2 15 = 3 by decide] using h

-- Zero has every positive length, including on the zero-dimensional space.
example (k : ℕ) (hk : 0 < k) : Has (0 : End ℚ (Fin 0 → ℚ)) k := by
  apply ((0 : End ℚ (Fin 0 → ℚ)).exists_list_commuting_squareZero_prod_iff k hk).mpr
  simp

-- Length zero is different: the empty product is the identity, without any square-zero condition.
example : Has (1 : End ℚ ℚ) 0 ∧ (1 : End ℚ ℚ) ^ 2 ≠ 0 := by
  exact ⟨⟨[], rfl, by simp, by simp, rfl⟩, by simp⟩

end SquareZeroCountTest
