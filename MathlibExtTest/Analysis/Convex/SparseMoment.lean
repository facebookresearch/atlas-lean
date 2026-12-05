/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SparseMomentSDP
import MathlibExt.Analysis.Convex.SparseMomentAtoms
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Geometry.Convex.Cone.Face.Lattice

/-! Boundary and sign checks on sparse moments, the projection maps and distance epigraph. -/

public section

open SparseMoment Set

private abbrev A : Finset ℕ := {1, 3}
private def a₁ : A := ⟨1, by decide⟩
private def a₃ : A := ⟨3, by decide⟩

-- No degree zero is needed for the obstruction to constant densities.
example : stepMoments A 0 ≠ momentCone A :=
  stepMoments_zero_ne_momentCone a₁ a₃ (by decide)

-- An interior jump is counted once and belongs to its left piece.
private noncomputable def jump (x : ℝ) : ℝ := if x ≤ 1 / 2 then 0 else 2

example : jump ∈ stepDensities 1 ∩ monotoneDensities .increasing := by
  have hn (x : ℝ) : 0 ≤ jump x := by unfold jump; split <;> norm_num
  refine ⟨⟨fun x _ => hn x, {1 / 2}, ?_, by simp, ?_⟩, fun x _ => hn x, ?_⟩
  · intro x hx
    have : x = 1 / 2 := by simpa using hx
    rw [this]; constructor <;> norm_num
  · intro x _ y _ h
    simp only [jump, h (1 / 2) (by simp)]
  · intro x _ y _ hxy
    change jump x ≤ jump y
    unfold jump
    split <;> split <;> norm_num
    linarith

example : jump ∉ stepDensities 0 ∧ jump ∉ monotoneDensities .decreasing := by
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := (mem_stepDensities_zero_iff jump).mp h
    have h₀ := hc 0 (by norm_num)
    have h₁ := hc 1 (by norm_num)
    norm_num [jump] at h₀ h₁
    linarith
  · intro h
    have bad := h.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) zero_le_one
    norm_num [jump] at bad

-- Moments of the atom at zero through degree three. On sparse degrees one and three,
-- ordinary coordinate deletion would give (0,0), not the shifted ray (1,0).
private def atomZero : ↥(Finset.Iic (A.max' (by decide))) → ℝ :=
  fun j => if j.val = 0 then 1 else 0

example : momentProjection A (by decide) none atomZero a₁ = 1 ∧
    momentProjection A (by decide) none atomZero a₃ = 0 := by
  norm_num [momentProjection, atomZero, a₁, a₃, A]

example : momentProjection A (by decide) (some .decreasing) atomZero a₁ = 1 / 2 ∧
    momentProjection A (by decide) (some .decreasing) atomZero a₃ = 0 := by
  norm_num [momentProjection, atomZero, a₁, a₃, A]

example : momentProjection A (by decide) (some .increasing) atomZero a₁ = 1 / 2 ∧
    momentProjection A (by decide) (some .increasing) atomZero a₃ = 1 / 4 := by
  have h (a : A) : momentProjection A (by decide) (some .increasing) atomZero a =
      ((a.val : ℝ) + 1)⁻¹ := by
    classical
    simp only [momentProjection, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      smul_eq_mul]
    let z : Finset.Iic (A.max' (by decide)) := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
    rw [Finset.sum_eq_single z]
    · simp [z, atomZero]
    · intro b _ hb
      have hne : b.val ≠ 0 := fun he => hb (Subtype.ext he)
      split <;> simp [atomZero, hne]
    · simp
  rw [h, h]
  norm_num [a₁, a₃]

-- Empty coordinates and a lone positive exponent both require zero breaks.
example : stepMoments ∅ 0 = momentCone ∅ := (stepMoments_zero_eq_iff _).2 (by simp)
example : stepMoments {7} 0 = momentCone {7} := (stepMoments_zero_eq_iff _).2 (by simp)

-- The shifted left endpoint is nonzero even though the unshifted curve vanishes at zero.
example : (fun a : A => if a.val = 1 then (1 : ℝ) else 0) ∈ stepMoments A 1 := by
  convert zero_pow_sub_min'_mem_stepMoments_one A (by decide) using 1
  funext a
  have ha : a.val = 1 ∨ a.val = 3 := by
    simpa only [A, Finset.mem_insert, Finset.mem_singleton] using a.property
  rcases ha with h | h <;> norm_num [h, A]

example : (fun a : A => (1 / 2 : ℝ) ^ (a.val - 1)) ∈ stepMoments A 2 := by
  simpa [A] using pow_sub_min'_mem_stepMoments_two A (by decide) (t := 1 / 2)
    (by constructor <;> norm_num)

example : (fun _ : A => (1 : ℝ)) ∈ stepMoments A 1 := one_mem_stepMoments_one A

-- Odd degree one requires m₀ ≥ m₁, not just nonnegative entries.
example : ¬ hausdorffPSD 1 (fun j => if j.val = 0 then 1 else 2) := by
  intro h
  simp only [hausdorffPSD, Nat.not_even_one, ↓reduceIte] at h
  have bad := h.2.diag_nonneg (i := 0)
  norm_num [Matrix.hankelFin] at bad

-- Even degree two also requires the localizing inequality m₁ ≥ m₂.
example : ¬ hausdorffPSD 2 (fun j => if j.val = 2 then 2 else 1) := by
  intro h
  simp only [hausdorffPSD, even_two, ↓reduceIte] at h
  have bad := h.2.diag_nonneg (i := 0)
  norm_num [Matrix.hankelFin] at bad

-- Two breaks are not a lower bound for each interior atom. At exponents zero and one,
-- the constant unit density already matches the point mass at the midpoint.
example : (fun a : ↥({0, 1} : Finset ℕ) => (1 / 2 : ℝ) ^ a.val) ∈ stepMoments {0, 1} 0 := by
  apply subset_closure
  refine ⟨fun _ => 1, (mem_stepDensities_zero_iff _).2 ⟨1, zero_le_one, fun _ _ => rfl⟩, ?_⟩
  funext a
  rw [densityMoment_const]
  have ha : a.val = 0 ∨ a.val = 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using a.property
  rcases ha with h | h <;> norm_num [h]

-- Monotonicity alone does not admit a signed density, in either direction.
example (d : Direction) : (fun _ : ℝ => (-1 : ℝ)) ∉ monotoneDensities d := by
  intro h
  have hn := h.1 0 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  norm_num at hn

-- Every lattice face has an extreme carrier; it need not be exhibited as an exposed face.
example (F : (momentPointedCone A).Face) : IsExtreme ℝ (momentCone A) (F : Set (A → ℝ)) :=
  F.isFaceOf.isExtreme

-- The original linear-image optimization statement follows by specializing the set theorem.
example {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [DecidableEq ι]
    (S : Set E) (L : E →ₗ[ℝ] (ι → ℝ)) (p : ι → ℝ) (t : ℝ) :
    IsLeast ((fun v : ι → ℝ => ∑ i, (v i - p i) ^ 2) '' (L '' S)) t ↔
      IsLeast {u : ℝ | ∃ x ∈ S, (distancePencil (L x - p) u).PosSemidef} t := by
  simpa only [Set.exists_mem_image] using isLeast_squaredDistance_iff (L '' S) p t

-- The generalized theorem also applies when there is no feasible point.
example (p : Unit → ℝ) (t : ℝ) :
    ¬ IsLeast {u : ℝ | ∃ v ∈ (∅ : Set (Unit → ℝ)), (distancePencil (v - p) u).PosSemidef} t := by
  rw [← isLeast_squaredDistance_iff, Set.image_empty]
  exact fun h => h.1

/-- The epigraph includes its boundary but excludes strictly smaller squared distances. -/
theorem SparseMomentTest.distancePencil_threshold :
    (distancePencil (fun _ : Unit => (3 : ℝ)) 9).PosSemidef ∧
    ¬ (distancePencil (fun _ : Unit => (3 : ℝ)) 8).PosSemidef := by
  norm_num [distancePencil_posSemidef_iff]
