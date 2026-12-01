/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Normed.Module.Connected
import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree

@[expose] public section

section
namespace MathlibExt.Topology.FixedPoint.BrouwerWanted

open Metric
open scoped CategoryTheory
open scoped InnerProductSpace

/-- The closed unit ball in `EuclideanSpace ℝ (Fin n)` is contractible. -/
private theorem contractibleSpace_closedBall_euclidean {n : ℕ} :
    ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  Metric.contractibleSpace_closedBall zero_le_one

/-- The unit sphere in `EuclideanSpace ℝ (Fin 0)` is empty: every such vector is `0`,
whose norm is `0 ≠ 1`. -/
private theorem sphere_fin_zero_isEmpty : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  rw [isEmpty_iff]
  intro x
  have hx : (x : EuclideanSpace ℝ (Fin 0)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 := x.2
  rw [mem_sphere_zero_iff_norm] at hx
  have h0 : (x : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ 0
  rw [h0] at hx
  simp at hx

/-- Reduced integral singular homology of the closed unit ball vanishes in every degree. -/
private theorem isZero_reducedSingularHomology_closedBall (m k : ℕ) :
    CategoryTheory.Limits.IsZero
      (AlgebraicTopology.reducedSingularHomology AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) k
        (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))) :=
  @AlgebraicTopology.isZero_reducedSingularHomology_of_contractible _ _ _ _ _ _ _ _
    contractibleSpace_closedBall_euclidean

/-- `S^m` is not a retract of any space with vanishing `H̃_m`: the identity of `S^m`
factors through `W`, so its degree is both `𝟙` and `0`. -/
private theorem not_retract_sphere_of_contractible {m : ℕ} {W : TopCat.{0}}
    (hW : CategoryTheory.Limits.IsZero
      (AlgebraicTopology.reducedSingularHomology AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) m W))
    (i : TopCat.sphere.{0} m ⟶ W) (ρ : W ⟶ TopCat.sphere.{0} m)
    (h : i ≫ ρ = 𝟙 _) : False := by
  have hdeg0 := AlgebraicTopology.reducedSphereDegreeEndomorphism_eq_zero_of_factorization
    (AddCommGrpCat.of ℤ) m i ρ h.symm hW
  have hdeg1 := AlgebraicTopology.reducedSphereDegreeEndomorphism_id (AddCommGrpCat.of ℤ) m
  have h10 : (𝟙 (AddCommGrpCat.of ℤ) : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) = 0 := by
    rw [← hdeg1, hdeg0]
  have hcongr := congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => φ.hom (1 : ℤ)) h10
  simp at hcongr

/-- The inclusion of the unit sphere into the closed unit ball as a `TopCat` morphism. -/
private def sphereIncl_topCat (m : ℕ) :
    TopCat.sphere.{0} m ⟶ TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  TopCat.ofHom
    { toFun := fun x =>
        ⟨Subtype.val (ULift.down x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
          sphere_subset_closedBall
            (Subtype.property
              (ULift.down x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))⟩
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_uliftDown) _ }

/-- A retraction onto the unit sphere as a `TopCat` morphism. -/
private def retraction_topCat (m : ℕ)
    (r : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hr : Continuous r) :
    TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ⟶ TopCat.sphere.{0} m :=
  TopCat.ofHom
    { toFun := fun y => ULift.up (r y)
      continuous_toFun := continuous_uliftUp.comp hr }

/-- The inclusion followed by the retraction is the identity on `S^m`. -/
private theorem sphereIncl_retraction_comp (m : ℕ)
    (r : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hr : Continuous r)
    (hret : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      r ⟨(x : EuclideanSpace ℝ (Fin (m + 1))), sphere_subset_closedBall x.2⟩ = x) :
    sphereIncl_topCat m ≫ retraction_topCat m r hr = 𝟙 _ := by
  ext x
  have hcomp : (sphereIncl_topCat m ≫ retraction_topCat m r hr) x =
      ((ULift.up (r ⟨((ULift.down x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
        EuclideanSpace ℝ (Fin (m + 1))),
          sphere_subset_closedBall
            (ULift.down x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).2⟩) :
        ULift (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :
        ↥(TopCat.sphere.{0} m)) := rfl
  rw [hcomp]
  have h := hret (ULift.down x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  have h2 : r ⟨((ULift.down x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
        EuclideanSpace ℝ (Fin (m + 1))),
          sphere_subset_closedBall
            (ULift.down x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).2⟩ =
      (ULift.down x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := h
  rw [h2]
  have hid : ((𝟙 (TopCat.sphere.{0} m)) x : ↥(TopCat.sphere.{0} m)) = x := rfl
  rw [hid]
  cases x with
  | up y => rfl

/--
There is no continuous retraction from `closedBall 0 1 ⊆ ℝ^n` onto `sphere 0 1 ⊆ ℝ^n` fixing the
sphere pointwise. Source: L. E. J. Brouwer, no-retraction theorem, equivalent to Brouwer
fixed-point, Math. Ann. 71 (1911); Lee, Introduction to Smooth Manifolds; Lean states continuous
no-retraction specialization for `closedBall → sphere`.

Proves `Wanted` entry `noRetraction_closedBall_onto_sphere`.
-/
theorem noRetraction_closedBall_onto_sphere
    {n : ℕ} :
    ¬ ∃ (r : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      Continuous r ∧
        ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          r ⟨(x : EuclideanSpace ℝ (Fin n)),
            sphere_subset_closedBall x.2⟩ = x := by
  rintro ⟨r, hr, hret⟩
  cases n with
  | zero =>
    have h0 : (0 : EuclideanSpace ℝ (Fin Nat.zero)) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin Nat.zero)) 1 := by simp
    have e := r ⟨_, h0⟩
    exact @IsEmpty.false _ sphere_fin_zero_isEmpty e
  | succ m =>
    exact not_retract_sphere_of_contractible
      (isZero_reducedSingularHomology_closedBall m m)
      (sphereIncl_topCat m) (retraction_topCat m r hr)
      (sphereIncl_retraction_comp m r hr hret)

/-- Displacement vector `x - f x` in the ambient Euclidean space. -/
private def brouwerDisp {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n) :=
  (x : EuclideanSpace ℝ (Fin n)) - (f x : EuclideanSpace ℝ (Fin n))

/-- Inner product of `x` with its displacement vector. -/
private noncomputable def brouwerInner {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  ⟪(x : EuclideanSpace ℝ (Fin n)), brouwerDisp f x⟫_ℝ

/-- Discriminant of the ray quadratic. -/
private noncomputable def brouwerDisc {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (brouwerInner f x) ^ 2 + ‖brouwerDisp f x‖ ^ 2 * (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)

/-- Hitting time of the ray with the unit sphere. -/
private noncomputable def brouwerTime {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  (-brouwerInner f x + Real.sqrt (brouwerDisc f x)) / ‖brouwerDisp f x‖ ^ 2

/-- The retraction candidate in ambient coordinates. -/
private noncomputable def brouwerPoint {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n) :=
  (x : EuclideanSpace ℝ (Fin n)) + brouwerTime f x • brouwerDisp f x

/-- Every point of the closed unit ball has norm at most one. -/
private theorem brouwerBall_norm {n : ℕ}
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp x.2

/-- Under the no-fixed-point assumption the displacement never vanishes. -/
private theorem brouwerDisp_ne_zero {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hno : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x ≠ x)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : brouwerDisp f x ≠ 0 := by
  intro h
  apply hno x
  have hval : (x : EuclideanSpace ℝ (Fin n)) = (f x : EuclideanSpace ℝ (Fin n)) := by
    have h0 : (x : EuclideanSpace ℝ (Fin n)) - (f x : EuclideanSpace ℝ (Fin n)) = 0 := h
    exact sub_eq_zero.mp h0
  exact Subtype.ext hval.symm

/-- The squared norm of the displacement never vanishes. -/
private theorem brouwerDisp_norm_sq_ne_zero {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hno : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x ≠ x)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖brouwerDisp f x‖ ^ 2 ≠ 0 :=
  pow_ne_zero 2 (norm_ne_zero_iff.mpr (brouwerDisp_ne_zero f hno x))

/-- The discriminant is nonnegative on the closed ball. -/
private theorem brouwerDisc_nonneg {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : 0 ≤ brouwerDisc f x := by
  unfold brouwerDisc
  apply add_nonneg (sq_nonneg _)
  apply mul_nonneg (sq_nonneg _)
  have h1 := brouwerBall_norm x
  have h0 : 0 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ := norm_nonneg _
  nlinarith

/-- Quadratic identity: the hitting time puts the ray on the sphere. -/
private theorem brouwerQuad_identity {n : ℕ} (xv d : EuclideanSpace ℝ (Fin n))
    (hDne : ‖d‖ ^ 2 ≠ 0)
    (hs : 0 ≤ (⟪xv, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (1 - ‖xv‖ ^ 2))) :
    ‖xv + ((-⟪xv, d⟫_ℝ + Real.sqrt (⟪xv, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (1 - ‖xv‖ ^ 2))) /
      ‖d‖ ^ 2) • d‖ ^ 2 = 1 := by
  have hS2 : (Real.sqrt (⟪xv, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (1 - ‖xv‖ ^ 2))) ^ 2 =
      (⟪xv, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (1 - ‖xv‖ ^ 2)) := Real.sq_sqrt hs
  set t := (-⟪xv, d⟫_ℝ + Real.sqrt (⟪xv, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (1 - ‖xv‖ ^ 2))) /
    ‖d‖ ^ 2 with ht
  set S := Real.sqrt (⟪xv, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (1 - ‖xv‖ ^ 2)) with hS
  set c := ⟪xv, d⟫_ℝ with hc
  set D := ‖d‖ ^ 2 with hD
  set e := 1 - ‖xv‖ ^ 2 with he
  have hexpand : ‖xv + t • d‖ ^ 2 = ‖xv‖ ^ 2 + 2 * (t * c) + t ^ 2 * D := by
    conv_lhs => rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hDt : D * t = -c + S := by
    rw [ht]
    field_simp
  have hDS : D * (t ^ 2 * D + 2 * t * c - e) = 0 := by
    have hrr : D * (t ^ 2 * D + 2 * t * c - e) =
        (D * t) ^ 2 + 2 * c * (D * t) - D * e := by
      ring
    rw [hrr, hDt]
    linear_combination hS2
  have hX : t ^ 2 * D + 2 * t * c - e = 0 := by
    rcases mul_eq_zero.mp hDS with h | h
    · exact absurd h hDne
    · exact h
  have he2 : e = 1 - ‖xv‖ ^ 2 := rfl
  linear_combination hexpand + hX + he2

/-- The ray from `x` through the displacement lands at norm squared one. -/
private theorem brouwerPoint_norm_sq {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hno : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x ≠ x)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖brouwerPoint f x‖ ^ 2 = 1 := by
  have hDne : ‖(x : EuclideanSpace ℝ (Fin n)) - (f x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≠ 0 :=
    brouwerDisp_norm_sq_ne_zero f hno x
  have hs : 0 ≤ (⟪(x : EuclideanSpace ℝ (Fin n)),
      (x : EuclideanSpace ℝ (Fin n)) - (f x : EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 2 +
      ‖(x : EuclideanSpace ℝ (Fin n)) - (f x : EuclideanSpace ℝ (Fin n))‖ ^ 2 *
        (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) :=
    brouwerDisc_nonneg f x
  exact brouwerQuad_identity _ _ hDne hs

/-- The retraction candidate lands on the unit sphere. -/
private theorem brouwerPoint_norm {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hno : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x ≠ x)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖brouwerPoint f x‖ = 1 := by
  have hsq := brouwerPoint_norm_sq f hno x
  have hnn := norm_nonneg (brouwerPoint f x)
  have h := sq_eq_one_iff.mp hsq
  rcases h with h | h
  · exact h
  · rw [h] at hnn
    norm_num at hnn

/-- The displacement is continuous. -/
private theorem brouwerDisp_cont {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Continuous f) : Continuous fun x => brouwerDisp f x :=
  continuous_subtype_val.sub (continuous_subtype_val.comp hf)

/-- The inner product coordinate is continuous. -/
private theorem brouwerInner_cont {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Continuous f) : Continuous fun x => brouwerInner f x :=
  continuous_subtype_val.inner (brouwerDisp_cont f hf)

/-- The discriminant is continuous. -/
private theorem brouwerDisc_cont {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Continuous f) : Continuous fun x => brouwerDisc f x := by
  unfold brouwerDisc
  exact ((brouwerInner_cont f hf).pow 2).add
    (((brouwerDisp_cont f hf).norm.pow 2).mul
      (continuous_const.sub (continuous_subtype_val.norm.pow 2)))

/-- The hitting time is continuous. -/
private theorem brouwerTime_cont {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Continuous f) (hDne : ∀ x, ‖brouwerDisp f x‖ ^ 2 ≠ 0) :
    Continuous fun x => brouwerTime f x := by
  unfold brouwerTime
  exact (((brouwerInner_cont f hf).neg.add (brouwerDisc_cont f hf).sqrt).div
    ((brouwerDisp_cont f hf).norm.pow 2) (fun x => hDne x))

/-- The retraction candidate is continuous in ambient coordinates. -/
private theorem brouwerPoint_cont {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Continuous f) (hDne : ∀ x, ‖brouwerDisp f x‖ ^ 2 ≠ 0) :
    Continuous fun x => brouwerPoint f x := by
  unfold brouwerPoint
  exact continuous_subtype_val.add ((brouwerTime_cont f hf hDne).smul (brouwerDisp_cont f hf))

/-- The retraction from the closed ball to the unit sphere. -/
private noncomputable def brouwerRetract {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hno : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x ≠ x) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  fun x => ⟨brouwerPoint f x, mem_sphere_zero_iff_norm.mpr (brouwerPoint_norm f hno x)⟩

/-- The retraction is continuous. -/
private theorem brouwerRetract_cont {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hno : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x ≠ x)
    (hf : Continuous f) : Continuous (brouwerRetract f hno) := by
  have hDne : ∀ x, ‖brouwerDisp f x‖ ^ 2 ≠ 0 := fun x => brouwerDisp_norm_sq_ne_zero f hno x
  exact Continuous.subtype_mk (brouwerPoint_cont f hf hDne) _

/-- On the sphere the hitting time vanishes. -/
private theorem brouwerTime_of_mem_sphere {n : ℕ} (xv fv : EuclideanSpace ℝ (Fin n))
    (hx : ‖xv‖ = 1) (hf : ‖fv‖ ≤ 1) :
    (-⟪xv, xv - fv⟫_ℝ +
        Real.sqrt (⟪xv, xv - fv⟫_ℝ ^ 2 + ‖xv - fv‖ ^ 2 * (1 - ‖xv‖ ^ 2))) /
      ‖xv - fv‖ ^ 2 = 0 := by
  have h1 : (1 : ℝ) - ‖xv‖ ^ 2 = 0 := by
    rw [hx]
    norm_num
  have hcc : ⟪xv, xv - fv⟫_ℝ = 1 - ⟪xv, fv⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hx, one_pow]
  have hle : ⟪xv, fv⟫_ℝ ≤ 1 := by
    have h := real_inner_le_norm xv fv
    rw [hx, one_mul] at h
    exact le_trans h hf
  have hc : 0 ≤ ⟪xv, xv - fv⟫_ℝ := by
    rw [hcc]
    linarith
  have hs : ⟪xv, xv - fv⟫_ℝ ^ 2 + ‖xv - fv‖ ^ 2 * (1 - ‖xv‖ ^ 2) =
      ⟪xv, xv - fv⟫_ℝ ^ 2 := by
    rw [h1, mul_zero, add_zero]
  rw [hs, Real.sqrt_sq hc, neg_add_cancel, zero_div]

/-- The retraction fixes every point of the unit sphere. -/
private theorem brouwerRetract_fixes {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hno : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x ≠ x)
    (xs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    brouwerRetract f hno ⟨(xs : EuclideanSpace ℝ (Fin n)),
      sphere_subset_closedBall xs.2⟩ = xs := by
  set xb : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨(xs : EuclideanSpace ℝ (Fin n)), sphere_subset_closedBall xs.2⟩ with hxb
  have hxbv : (xb : EuclideanSpace ℝ (Fin n)) = (xs : EuclideanSpace ℝ (Fin n)) := rfl
  have hnormx : ‖(xs : EuclideanSpace ℝ (Fin n))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp xs.2
  have hx1 : ‖(xb : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    rw [hxbv]
    exact hnormx
  have ht0 : brouwerTime f xb = 0 :=
    brouwerTime_of_mem_sphere _ _ hx1 (brouwerBall_norm (f xb))
  have hrval : brouwerPoint f xb = (xs : EuclideanSpace ℝ (Fin n)) := by
    have hrr : brouwerPoint f xb = (xb : EuclideanSpace ℝ (Fin n)) := by
      change (xb : EuclideanSpace ℝ (Fin n)) + brouwerTime f xb • brouwerDisp f xb =
        (xb : EuclideanSpace ℝ (Fin n))
      rw [ht0, zero_smul, add_zero]
    exact hrr.trans hxbv
  apply Subtype.ext
  exact hrval

/--
Every continuous self-map of the closed unit ball in `ℝ^n` has a fixed point. Source: L. E. J.
Brouwer, Math. Ann. 71 (1911) fixed-point theorem; Munkres, Topology; Hatcher, Algebraic Topology;
Lean states closed-ball `EuclideanSpace ℝ (Fin n)` specialization via `closedBall (0) 1`.

Proves `Wanted` entry `brouwer_fixedPoint_closedBall`.
-/
theorem brouwer_fixedPoint_closedBall
    {n : ℕ}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf : Continuous f) :
    ∃ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x = x := by
  by_contra hcon
  have hno : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, f x ≠ x :=
    fun x h => hcon ⟨x, h⟩
  exact MathlibExt.Topology.FixedPoint.BrouwerWanted.noRetraction_closedBall_onto_sphere
    ⟨brouwerRetract f hno, brouwerRetract_cont f hno hf, brouwerRetract_fixes f hno⟩

end MathlibExt.Topology.FixedPoint.BrouwerWanted
end
