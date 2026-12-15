/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LatticePolytopeEhrhartCounts
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for lattice polytopes and polynomials counting their lattice points

The unit interval $[0, 1] \subseteq \mathbb{R}^1$, spanned by the lattice points $0$ and $1$, is
full-dimensional, and $X + 1$ counts its lattice points: $|k[0, 1] \cap \mathbb{Z}| = k + 1$. A
single point of $\mathbb{R}^1$ is not full-dimensional, nor is the empty subset of
$\mathbb{R}^0$, although the direction of its affine span is all of $\mathbb{R}^0$.
-/

namespace MathlibExtTest.Combinatorics.LatticePolytopeEhrhartCounts

open MetaMathlibExt Polynomial

public noncomputable section

example : latticePointToReal (![2, -3] : Fin 2 → ℤ) = ![2, -3] := by
  ext i
  fin_cases i <;> simp [latticePointToReal]

/-- The lattice polytope spanned by `0` and `1` in `ℝ^1` is the unit interval. -/
public theorem mem_latticePolytope_zero_one_iff (x : Fin 1 → ℝ) :
    x ∈ latticePolytope ({0, 1} : Finset (Fin 1 → ℤ)) ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  have h0 : latticePointToReal (0 : Fin 1 → ℤ) = 0 := by
    ext i
    simp [latticePointToReal]
  have h1 : latticePointToReal (1 : Fin 1 → ℤ) = 1 := by
    ext i
    simp [latticePointToReal]
  rw [latticePolytope, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, h0, h1, convexHull_pair]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [smul_zero, zero_add, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact ⟨hb, by linarith⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨1 - x 0, x 0, by linarith, hx0, by ring, ?_⟩
    ext i
    fin_cases i
    simp

/-- The unit interval is full-dimensional in `ℝ^1`. -/
public theorem isFullDimensional_latticePolytope_zero_one :
    IsFullDimensional (latticePolytope ({0, 1} : Finset (Fin 1 → ℤ))) := by
  have h0 : (0 : Fin 1 → ℝ) ∈ latticePolytope ({0, 1} : Finset (Fin 1 → ℤ)) :=
    (mem_latticePolytope_zero_one_iff 0).mpr (by simp)
  have h1 : (1 : Fin 1 → ℝ) ∈ latticePolytope ({0, 1} : Finset (Fin 1 → ℤ)) :=
    (mem_latticePolytope_zero_one_iff 1).mpr (by simp)
  refine ⟨⟨0, h0⟩, ?_⟩
  rw [direction_affineSpan, eq_top_iff]
  intro v _
  have hv : v = v 0 • ((1 : Fin 1 → ℝ) -ᵥ (0 : Fin 1 → ℝ)) := by
    ext i
    fin_cases i
    simp
  rw [hv]
  exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ h1 h0)

/-- A single point of `ℝ^1` is not full-dimensional. -/
example : ¬ IsFullDimensional (latticePolytope ({0} : Finset (Fin 1 → ℤ))) := by
  rintro ⟨-, h⟩
  rw [latticePolytope, Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
    direction_affineSpan, vectorSpan_singleton] at h
  exact bot_ne_top h

/-- Nonemptiness is what fails for the empty subset of `ℝ^0`. -/
example : ¬ IsFullDimensional (∅ : Set (Fin 0 → ℝ)) ∧
    (affineSpan ℝ (∅ : Set (Fin 0 → ℝ))).direction = ⊤ := by
  refine ⟨fun h => Set.not_nonempty_empty h.1, ?_⟩
  rw [eq_top_iff]
  intro v _
  rw [Subsingleton.elim v 0]
  exact Submodule.zero_mem _

/-- The integer points of the dilate `k [0, 1]` are `0, 1, ..., k`. -/
private theorem dilate_inter_range (k : ℕ) :
    ((fun x : Fin 1 → ℚ => (k : ℚ) • x) ''
        {x : Fin 1 → ℚ | (fun i => (x i : ℝ)) ∈ latticePolytope ({0, 1} : Finset (Fin 1 → ℤ))}) ∩
      Set.range (fun z : Fin 1 → ℤ => fun i => (z i : ℚ)) =
      (fun n : ℕ => fun _ : Fin 1 => (n : ℚ)) '' ↑(Finset.range (k + 1)) := by
  have hmem : ∀ x : Fin 1 → ℚ,
      (fun i => (x i : ℝ)) ∈ latticePolytope ({0, 1} : Finset (Fin 1 → ℤ)) ↔
        0 ≤ x 0 ∧ x 0 ≤ 1 := by
    intro x
    rw [mem_latticePolytope_zero_one_iff]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, hmem,
    Finset.coe_range, Set.mem_Iio]
  constructor
  · rintro ⟨⟨x, ⟨hx0, hx1⟩, rfl⟩, z, hz⟩
    have hz0 : (z 0 : ℚ) = k * x 0 := by
      simpa using congrFun hz 0
    have hlo : (0 : ℚ) ≤ z 0 := by
      rw [hz0]
      positivity
    have hhi : (z 0 : ℚ) ≤ k := by
      rw [hz0]
      exact mul_le_of_le_one_right (Nat.cast_nonneg k) hx1
    have hlo' : 0 ≤ z 0 := by exact_mod_cast hlo
    have hhi' : z 0 ≤ k := by exact_mod_cast hhi
    refine ⟨(z 0).toNat, by omega, ?_⟩
    funext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, ← hz0]
    exact_mod_cast Int.toNat_of_nonneg hlo'
  · rintro ⟨n, hn, rfl⟩
    have hnk : n ≤ k := Nat.lt_succ_iff.mp hn
    have h01 : 0 ≤ (n : ℚ) / k ∧ (n : ℚ) / k ≤ 1 := by
      refine ⟨by positivity, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [div_le_one (by exact_mod_cast hk)]
        exact_mod_cast hnk
    refine ⟨⟨fun _ => (n : ℚ) / k, h01, ?_⟩, fun _ => (n : ℤ), by simp⟩
    funext i
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : n = 0 := by omega
      simp [this]
    · have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp

/-- `X + 1` counts the lattice points of the dilates of the unit interval. -/
public theorem ehrhartCounts_zero_one :
    EhrhartCounts ({0, 1} : Finset (Fin 1 → ℤ)) (X + 1) := by
  intro k
  have hinj : Function.Injective (fun n : ℕ => fun _ : Fin 1 => (n : ℚ)) := fun m n h => by
    simpa using congrFun h 0
  rw [ordinaryEhrhartCount, dilate_inter_range, Set.ncard_image_of_injective _ hinj,
    Set.ncard_coe_finset, Finset.card_range]
  simp

end

end MathlibExtTest.Combinatorics.LatticePolytopeEhrhartCounts
