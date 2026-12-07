/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OrbitQuotientLocal
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests for the orbit space near an orbit
-/

@[expose] public section

open Metric MulAction

namespace MathlibExtTest.Topology.MetricSpace.OrbitQuotientLocal

attribute [local instance] MulAction.orbitPseudoMetricSpace AddAction.orbitPseudoMetricSpace

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [PseudoMetricSpace X] [IsIsometricSMul Γ X]

-- Stabilizer elements act on the ball by the ambient action.
example {x : X} {r : ℝ} (g : stabilizer Γ x) (y : ball x r) :
    ((g • y : ball x r) : X) = (g : Γ) • (y : X) :=
  rfl

-- Under the `2 r` bound, the local homeomorphism is the quotient map on representatives.
example {x : X} {r : ℝ} (hgap : ∀ g : Γ, g • x ≠ x → 2 * r ≤ dist x (g • x)) (y : ball x r) :
    (ballOrbitHomeomorph hgap (Quotient.mk _ y) : orbitRel.Quotient Γ X) =
      Quotient.mk (orbitRel Γ X) (y : X) :=
  rfl

-- Under the `4 r` bound, distances in the local quotient are distances in the orbit space.
example {x : X} {r : ℝ} (hgap : ∀ g : Γ, g • x ≠ x → 4 * r ≤ dist x (g • x))
    (q p : orbitRel.Quotient (stabilizer Γ x) (ball x r)) :
    dist (ballOrbitIsometryEquiv hgap q) (ballOrbitIsometryEquiv hgap p) = dist q p :=
  (ballOrbitIsometryEquiv hgap).dist_eq q p

-- Elements sending a point of the ball into the ball fix the centre.
example {x y z : X} {r : ℝ} (hgap : ∀ g : Γ, g • x ≠ x → 2 * r ≤ dist x (g • x))
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) {g : Γ} (hg : g • z = y) : g • x = x :=
  mem_stabilizer_of_smul_eq hgap hy hz hg

/-- The group `ℤˣ = {1, -1}` acts isometrically on `ℝ` by `t ↦ ± t`. -/
local instance : IsIsometricSMul ℤˣ ℝ :=
  ⟨fun u ↦ Isometry.of_dist_eq fun a b ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp [Units.smul_def, Real.dist_eq]⟩

-- A non-trivial stabilizer: `-1` fixes `0`, so the stabilizer of `0` is all of `ℤˣ`, the bound
-- holds for every radius, and `(-1, 1) / ±1` is isometric to the ball of radius `1` in `ℝ / ±1`.
example : (-1 : ℤˣ) ∈ stabilizer ℤˣ (0 : ℝ) ∧ (-1 : ℤˣ) ≠ 1 :=
  ⟨by simp [mem_stabilizer_iff], by decide⟩

example : Nonempty (orbitRel.Quotient (stabilizer ℤˣ (0 : ℝ)) (ball (0 : ℝ) 1) ≃ᵢ
    ball (Quotient.mk (orbitRel ℤˣ ℝ) (0 : ℝ) : orbitRel.Quotient ℤˣ ℝ) 1) :=
  ⟨ballOrbitIsometryEquiv fun g hg ↦ absurd (by simp) hg⟩

-- The finite group `ℤˣ` acts properly discontinuously, so every point has a local model.
example (x : ℝ) : ∃ r > 0, ∃ e : orbitRel.Quotient (stabilizer ℤˣ x) (ball x r) ≃ᵢ
    ball (Quotient.mk (orbitRel ℤˣ ℝ) x : orbitRel.Quotient ℤˣ ℝ) r,
    ∀ y : ball x r, (e (Quotient.mk _ y) : orbitRel.Quotient ℤˣ ℝ) = Quotient.mk _ (y : ℝ) :=
  exists_ballOrbitIsometryEquiv x

-- Properly discontinuous actions on metric spaces have a local isometric model at every point.
example {Y : Type*} [MetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]
    [ProperlyDiscontinuousSMul Γ Y] (x : Y) :
    ∃ s > 0, ∀ g : Γ, g • x ≠ x → s ≤ dist x (g • x) :=
  exists_pos_le_dist_smul_of_properlyDiscontinuousSMul x

/-- Translations by the integers act isometrically on `ℝ`. -/
local instance : IsIsometricVAdd (AddSubgroup.zmultiples (1 : ℝ)) ℝ :=
  ⟨fun c ↦ isometry_vadd ℝ (c : ℝ)⟩

-- The additive version: nonzero integer translations of `ℝ` move every point by at least `1`, so
-- the ball of radius `1 / 4` about `x` maps isometrically onto its image in `ℝ / ℤ`.
example (x : ℝ) :
    Nonempty (AddAction.orbitRel.Quotient (AddAction.stabilizer (AddSubgroup.zmultiples (1 : ℝ)) x)
        (ball x (1 / 4)) ≃ᵢ
      ball (Quotient.mk (AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ)) ℝ) x :
        AddAction.orbitRel.Quotient (AddSubgroup.zmultiples (1 : ℝ)) ℝ) (1 / 4)) := by
  refine ⟨AddAction.ballOrbitIsometryEquiv fun g hg ↦ ?_⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 g.2
  have hgx : g +ᵥ x = (n : ℝ) + x := by
    rw [AddSubgroup.vadd_def, vadd_eq_add, ← hn, zsmul_one]
  rw [hgx] at hg ⊢
  have hn0 : n ≠ 0 := by rintro rfl; simp at hg
  rw [Real.dist_eq, show x - (n + x) = -n by ring, abs_neg]
  have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  linarith

end MathlibExtTest.Topology.MetricSpace.OrbitQuotientLocal
