/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.DissimilarityPacking

/-!
# Tests for packing numbers of a dissimilarity

The discrete dissimilarity on `Fin 3`, whose open balls of radius `1` are singletons: the
`1`-packing number of `Fin 3` is `3`, so, by monotonicity, every subset has a `2`-packing number at
most `3`. The zero dissimilarity on a nonempty type, whose open balls
of positive radius are the whole type: the packing number of the whole type is `1`, and that of a
proper subset is `0`. For a radius `ε ≤ 0` the balls are empty, and there is no packing number.
-/

namespace MathlibExtTest.Topology.MetricSpace.DissimilarityPacking

open Set Function

/-! ## The discrete dissimilarity on `Fin 3` -/

/-- The discrete dissimilarity on `Fin 3`: `0` on the diagonal and `1` elsewhere. -/
def discrete : Dissimilarity (Fin 3) where
  toFun x y := if x = y then 0 else 1
  nonneg' x y := by split_ifs <;> norm_num
  apply_self' _ := by simp

theorem discrete_apply (x y : Fin 3) : discrete x y = if x = y then 0 else 1 :=
  Dissimilarity.mk_apply _ _ _ x y

/-- Its open balls of radius `1` are singletons. -/
theorem discrete_ball_one (x : Fin 3) : discrete.ball x 1 = {x} := by
  ext y
  rw [Dissimilarity.mem_ball, discrete_apply, mem_singleton_iff]
  split_ifs with h
  · simp [h]
  · simp [Ne.symm h]

/-- The three points of `Fin 3` pack it with open balls of radius `1`. -/
theorem discrete_isPacking_id : discrete.IsPacking univ 1 (id : Fin 3 → Fin 3) := by
  refine ⟨fun j k hjk ↦ ?_, fun _ ↦ subset_univ _⟩
  simp only [onFun, id, discrete_ball_one, disjoint_singleton]
  exact hjk

/-- So the `1`-packing number of `Fin 3` is `3`. -/
theorem discrete_isPackingNumber_univ : discrete.IsPackingNumber univ 1 3 :=
  ⟨⟨id, discrete_isPacking_id⟩, fun _ ⟨_, hx⟩ ↦ by simpa using hx.card_le one_pos⟩

/-- By monotonicity, every set `A` has a `2`-packing number, at most `3`. -/
example (A : Set (Fin 3)) : ∃ m, discrete.IsPackingNumber A 2 m ∧ m ≤ 3 :=
  Dissimilarity.exists_isPackingNumber_le (subset_univ A) one_le_two discrete_isPackingNumber_univ

/-- On a finite type, the packing number exists for every positive radius. -/
example (A : Set (Fin 3)) : ∃ m, discrete.IsPackingNumber A (1 / 2) m :=
  discrete.exists_isPackingNumber_of_finite A (by norm_num)

/-! ## The zero dissimilarity -/

/-- The zero dissimilarity on a type `X`. -/
def zero (X : Type*) : Dissimilarity X where
  toFun _ _ := 0
  nonneg' _ _ := le_rfl
  apply_self' _ := rfl

/-- Its open balls of positive radius are the whole type. -/
theorem zero_ball {X : Type*} (x : X) {ε : ℝ} (hε : 0 < ε) : (zero X).ball x ε = univ := by
  ext y
  simp [zero, hε]

/-- On a nonempty type, the packing number of the whole type is `1` for every positive radius:
one ball is the whole type, and two balls meet. -/
example {X : Type*} [Nonempty X] {ε : ℝ} (hε : 0 < ε) : (zero X).IsPackingNumber univ ε 1 := by
  refine ⟨⟨fun _ ↦ Classical.arbitrary X, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk,
    fun _ ↦ subset_univ _⟩, fun m ⟨x, hx⟩ ↦ ?_⟩
  by_contra! hm
  have h := hx.1 (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hm⟩ by simp [Fin.ext_iff])
  simp only [onFun, zero_ball _ hε, disjoint_univ, univ_eq_empty_iff] at h
  exact not_isEmpty_of_nonempty X h

/-- The packing number of a proper subset is `0`: no ball fits in it. -/
example {X : Type*} {A : Set X} (hA : A ≠ univ) {ε : ℝ} (hε : 0 < ε) :
    (zero X).IsPackingNumber A ε 0 := by
  refine ⟨⟨Fin.elim0, Dissimilarity.isPacking_zero A ε _⟩, fun m ⟨x, hx⟩ ↦ ?_⟩
  by_contra! hm
  exact hA (univ_subset_iff.1 (zero_ball (x ⟨0, hm⟩) hε ▸ hx.2 ⟨0, hm⟩))

/-! ## Nonpositive radii -/

/-- For `ε = 0` the balls are empty, every `m` has a packing, and there is no packing number. -/
example (A : Set (Fin 3)) (m : ℕ) : ¬ discrete.IsPackingNumber A 0 m :=
  discrete.not_isPackingNumber_of_nonpos A le_rfl m

end MathlibExtTest.Topology.MetricSpace.DissimilarityPacking
