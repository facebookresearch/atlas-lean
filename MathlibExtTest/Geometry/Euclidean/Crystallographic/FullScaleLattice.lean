/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.FullScaleLattice

/-!
# Tests for full-scale lattices

These examples check that the integer lattice `ℤ²` is full-scale and that at most 196 points of
norm at most 2 in the plane are pairwise at distance at least 1, and apply the orthogonal-component
bound, the bounded denominators, the coordinate bound and the bounded integer matrix entries to an
abstract full-scale lattice with a basis of short lattice vectors.
-/

@[expose] public section

open Module Submodule Submodule.IsFullScale InnerProductSpace

namespace MathlibExtTest.Geometry.Euclidean.Crystallographic.FullScaleLattice

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The integer lattice `ℤ²` in the plane. -/
noncomputable abbrev intLattice : Submodule ℤ E² :=
  span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

-- `ℤ²` is full-scale: a nonzero integer vector has a coordinate of absolute value at least `1`.
theorem isFullScale_intLattice : intLattice.IsFullScale := by
  intro v hv hv0
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hv
  have hc : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (by simp [h])
  obtain ⟨i, hi⟩ := hc
  have hcoord : (∑ j, c j • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j) i = c i := by
    fin_cases i <;> simp
  calc (1 : ℝ) ≤ |(c i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    _ = ‖(∑ j, c j • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j) i‖ := by
        rw [hcoord, Real.norm_eq_abs]
    _ ≤ _ := PiLp.norm_apply_le _ _

-- Packing: at most `(2 ⌈3 * 2⌉ + 2) ^ 2 = 196` points of norm at most `2`, pairwise at distance at
-- least `1`, in the plane.
example (s : Finset E²) (hR : ∀ x ∈ s, ‖x‖ ≤ 2) (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ dist x y) :
    s.card ≤ 196 := by
  have h := s.card_le_of_one_le_dist hR hs
  have h2 : ⌈((2 : ℝ) + 1) * 2⌉₊ = 6 := by norm_num
  simpa [packingBound, finrank_euclideanSpace, h2] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} (hL : L.IsFullScale) {ι : Type*} [Fintype ι] [DecidableEq ι] (u : Basis ι ℝ E)
  (huL : ∀ i, u i ∈ L) (hu : ∀ i, ‖u i‖ ≤ 1)
include hL huL hu

-- A lattice vector outside the span of the other basis vectors is far from that span.
example (i : ι) :
    ((packingBound (finrank ℝ E) (Fintype.card {j // j ≠ i} / 2 + 1) : ℕ) : ℝ)⁻¹ <
      ‖u i - (span ℝ (Set.range fun j : {j // j ≠ i} ↦ u j)).starProjection (u i)‖ := by
  refine hL.inv_lt_norm_sub_starProjection (fun j : {j // j ≠ i} ↦ u j) (fun j ↦ huL j)
    (fun j ↦ hu j) (huL i) ?_
  intro h
  have h' := span_mono (R := ℝ) (s := Set.range fun j : {j // j ≠ i} ↦ u j)
    (t := u '' {j | j ≠ i}) (by rintro _ ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩) h
  exact u.linearIndependent.notMem_span_image (s := {j | j ≠ i}) (by simp) h'

-- Bounded denominators.
example {v : E} (hv : v ∈ L) :
    (packingBound (finrank ℝ E) (finrank ℝ E / 2)).factorial • v ∈ span ℤ (Set.range u) :=
  hL.factorial_smul_mem_span u huL hu hv

-- Bounded coordinates.
example (x : E) (i : ι) :
    |u.repr x i| ≤ packingBound (finrank ℝ E) (finrank ℝ E / 2 + 1) * ‖x‖ :=
  hL.abs_repr_le u huL hu x i

-- A linear isometry preserving the lattice has a bounded integer matrix after clearing
-- denominators.
example (A : E ≃ₗᵢ[ℝ] E) (hAL : ∀ v ∈ L, A v ∈ L) (i j : ι) :
    ∃ m : ℤ, (m : ℝ) = (packingBound (finrank ℝ E) (finrank ℝ E / 2)).factorial *
        u.repr (A (u j)) i ∧
      |m| ≤ (packingBound (finrank ℝ E) (finrank ℝ E / 2)).factorial *
        packingBound (finrank ℝ E) (finrank ℝ E / 2 + 1) :=
  hL.exists_int_eq_mul_repr u huL hu A.toLinearEquiv.toLinearMap hAL
    (fun j ↦ (A.norm_map (u j)).trans_le (hu j)) i j

end MathlibExtTest.Geometry.Euclidean.Crystallographic.FullScaleLattice
