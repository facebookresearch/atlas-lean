/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import PhyslibExt.Units.EngineeringFrames

/-!
# Homogeneous transformation matrices represent rigid motions

A proper orthogonal real `3 × 3` rotation and an arbitrary translation define a `4 × 4`
homogeneous matrix. We index the spatial coordinates by `Fin 3` and the last coordinate by
`Unit`. Matrix multiplication and inversion agree with composition and reversal of the existing
point-coordinate maps. These maps preserve Euclidean distance and the dot product of two
displacements from a common point; the linear part has determinant one. Pointwise coordinate
conversion on all points also determines the matrix, giving the frame-label cancellation rules.

## References

- Kevin M. Lynch and Frank C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
  Cambridge University Press, 2017, §3.3.1, Definition 3.13, equations (3.62), (3.64) and (3.65),
  Propositions 3.15–3.18 (pp. 89–91), and the frame-change rules (pp. 92–93).
  <https://modernrobotics.org/>
- `PhyslibExt.Units.EngineeringFrames` for the point-coordinate maps, displacement and dot
  product laws, and the quarter-turn example.
-/

open scoped Matrix

namespace Domains.Physics.Mechanics

open Units.EngineeringFrames

local notation "Rot₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "HomMatrix" => Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ

/- The points `(x, 1)` span the homogeneous coordinate space: the last basis vector is `(0, 1)`,
and each spatial basis vector is a difference `(eⱼ, 1) - (0, 1)`. -/
private lemma eq_of_mulVec_homogeneous_points {A B : HomMatrix}
    (h : ∀ x : Fin 3 → ℝ,
      A *ᵥ Sum.elim x (fun _ => 1) = B *ᵥ Sum.elim x (fun _ => 1)) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro i
  cases i with
  | inl j =>
    have hj : (Pi.single (Sum.inl j) 1 : Fin 3 ⊕ Unit → ℝ) =
        Sum.elim (Pi.single j 1) (fun _ => 1) - Sum.elim (0 : Fin 3 → ℝ) (fun _ => 1) := by
      funext k
      cases k <;> simp [Pi.single_apply]
    rw [hj, Matrix.mulVec_sub, Matrix.mulVec_sub, h, h]
  | inr u =>
    cases u
    have hu : (Pi.single (Sum.inr ()) 1 : Fin 3 ⊕ Unit → ℝ) =
        Sum.elim (0 : Fin 3 → ℝ) (fun _ => 1) := by
      funext k
      rcases k with k | ⟨⟩ <;> simp
    rw [hu, h]

/-- **Homogeneous transformation matrices represent rigid motions.** For `R ∈ SO(3)` and
`p ∈ ℝ³`, let `T(R, p) = [[R, p], [0, 1]]`, with rows and columns indexed by `Fin 3 ⊕ Unit`.
Write `H(x) = (x, 1)`, `F(R, p)(x) = p + R x` (`bodyToInertial p R x`), and
`G(R, p)(x) = Rᵀ (x - p)` (`inertialToBody p R x`).

1. The family contains the identity `T(I, 0) = I`. Its matrix product is
   `T(R, p) T(S, q) = T(RS, p + Rq)`, and its matrix inverse is
   `T(R, p)⁻¹ = T(R⁻¹, -Rᵀp)`, with `R⁻¹ = Rᵀ`. The inverse is two-sided, multiplication
   is associative, and some pair does not commute.
2. `T(R, p) H(x) = H(F(R, p)(x))`; the product acts on `H(x)` by composing the point maps
   right to left, and the matrix inverse acts on `H(x)` by the reverse point map `G(R, p)`.
3. `F(R, p)` preserves Euclidean distances (length is `√(v · v)`) and dot products of
   displacements from a common point, and its linear part has determinant `1`.
4. With `T_ab` mapping coordinates in `b` to those in `a`, if the point map for `T_ac` agrees
   on every point with the composition through `b`, then `T_ac = T_ab T_bc`. If the point
   maps for `T_ab` followed by `T_ba` recover every point, then `T_ba = T_ab⁻¹`.

Source: Kevin M. Lynch and Frank C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
§3.3.1, Definition 3.13, (3.62), (3.64)–(3.65), Propositions 3.15–3.18, and the frame-change
rules (pp. 89–93). -/
public theorem homogeneous_transformation_matrices_represent_rigid_motions :
    let T (R : Rot₃) (p : Fin 3 → ℝ) : HomMatrix :=
      Matrix.fromBlocks R.val (Matrix.replicateCol Unit p) 0 1
    let H (x : Fin 3 → ℝ) := Sum.elim x (fun _ : Unit => (1 : ℝ))
    let length (v : Fin 3 → ℝ) := Real.sqrt (v ⬝ᵥ v)
    (T 1 0 = 1 ∧
      (∀ R S p q, T R p * T S q = T (R * S) (bodyToInertial p R q)) ∧
      (∀ R p, (R⁻¹ : Rot₃).val = R.valᵀ ∧
        (T R p)⁻¹ = T R⁻¹ (-(R.valᵀ *ᵥ p)) ∧
        (T R p)⁻¹ * T R p = 1 ∧ T R p * (T R p)⁻¹ = 1) ∧
      (∀ R S U p q r, (T R p * T S q) * T U r = T R p * (T S q * T U r)) ∧
      (∃ R S p q, T R p * T S q ≠ T S q * T R p)) ∧
    ((∀ R p x, T R p *ᵥ H x = H (bodyToInertial p R x)) ∧
      (∀ R S p q x, (T R p * T S q) *ᵥ H x =
        H (bodyToInertial p R (bodyToInertial q S x))) ∧
      (∀ R p x, (T R p)⁻¹ *ᵥ H x = H (inertialToBody p R x))) ∧
    ((∀ R p x y, length (bodyToInertial p R x - bodyToInertial p R y) = length (x - y)) ∧
      (∀ R p x y z, (bodyToInertial p R x - bodyToInertial p R z) ⬝ᵥ
          (bodyToInertial p R y - bodyToInertial p R z) = (x - z) ⬝ᵥ (y - z)) ∧
      (∀ R : Rot₃, R.val.det = 1)) ∧
    ((∀ R_ab R_bc R_ac p_ab p_bc p_ac,
        (∀ x, bodyToInertial p_ac R_ac x =
          bodyToInertial p_ab R_ab (bodyToInertial p_bc R_bc x)) →
        T R_ac p_ac = T R_ab p_ab * T R_bc p_bc) ∧
      (∀ R_ab R_ba p_ab p_ba,
        (∀ x, bodyToInertial p_ba R_ba (bodyToInertial p_ab R_ab x) = x) →
        T R_ba p_ba = (T R_ab p_ab)⁻¹)) := by
  intro T H length
  have hid : T 1 0 = 1 := by
    simpa only [T, Submonoid.coe_one, Matrix.replicateCol_zero] using
      (Matrix.fromBlocks_one (l := Fin 3) (m := Unit) (α := ℝ))
  have hmul (R S : Rot₃) (p q : Fin 3 → ℝ) :
      T R p * T S q = T (R * S) (bodyToInertial p R q) := by
    simp [T, Matrix.fromBlocks_multiply, ← Matrix.replicateCol_mulVec,
      ← Matrix.replicateCol_add, bodyToInertial, add_comm]
  have hcoe (R : Rot₃) : (R⁻¹ : Rot₃).val = R.valᵀ := rfl
  have hinv (R : Rot₃) (p : Fin 3 → ℝ) :
      (T R p)⁻¹ = T R⁻¹ (-(R.valᵀ *ᵥ p)) ∧ (T R p)⁻¹ * T R p = 1 ∧
        T R p * (T R p)⁻¹ = 1 := by
    have horth := (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).1
    have hRT : R.val * R.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp horth
    have hleft : T R⁻¹ (-(R.valᵀ *ᵥ p)) * T R p = 1 := by
      rw [hmul, inv_mul_cancel, bodyToInertial, hcoe, neg_add_cancel, hid]
    have hright : T R p * T R⁻¹ (-(R.valᵀ *ᵥ p)) = 1 := by
      rw [hmul, mul_inv_cancel, bodyToInertial, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hRT,
        Matrix.one_mulVec, add_neg_cancel, hid]
    have heq := Matrix.inv_eq_left_inv hleft
    exact ⟨heq, heq.symm ▸ hleft, heq.symm ▸ hright⟩
  have hnoncomm : ∃ R S p q, T R p * T S q ≠ T S q * T R p := by
    refine ⟨quarterTurnZ, 1, 0, ![1, 0, 0], ?_⟩
    intro h
    rw [hmul, hmul] at h
    have hentry := congrArg (fun A : HomMatrix => A (Sum.inl 0) (Sum.inr ())) h
    have hv : quarterTurnZ.val *ᵥ ![1, 0, 0] = ![0, 1, 0] := quarterTurnZ_fixture.1
    simp [T, bodyToInertial, hv] at hentry
  have hpoint (R : Rot₃) (p x : Fin 3 → ℝ) : T R p *ᵥ H x = H (bodyToInertial p R x) := by
    have hcol : Matrix.replicateCol Unit p *ᵥ (fun _ => 1) = p := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    simp [T, H, Matrix.fromBlocks_mulVec, Function.comp_def, hcol, bodyToInertial, add_comm]
  have hcomp (R S : Rot₃) (p q x : Fin 3 → ℝ) : (T R p * T S q) *ᵥ H x =
      H (bodyToInertial p R (bodyToInertial q S x)) := by
    rw [← Matrix.mulVec_mulVec, hpoint, hpoint]
  have hinvPoint (R : Rot₃) (p x : Fin 3 → ℝ) : (T R p)⁻¹ *ᵥ H x = H (inertialToBody p R x) := by
    calc
      (T R p)⁻¹ *ᵥ H x = (T R p)⁻¹ *ᵥ (T R p *ᵥ H (inertialToBody p R x)) := by
        rw [hpoint, bodyToInertial_inertialToBody]
      _ = H (inertialToBody p R x) := by
        rw [Matrix.mulVec_mulVec, (hinv R p).2.1, Matrix.one_mulVec]
  have hdot (R : Rot₃) (p x y z : Fin 3 → ℝ) :
      (bodyToInertial p R x - bodyToInertial p R z) ⬝ᵥ
        (bodyToInertial p R y - bodyToInertial p R z) = (x - z) ⬝ᵥ (y - z) := by
    rw [bodyToInertial_sub_bodyToInertial, bodyToInertial_sub_bodyToInertial,
      bodyToInertialVec_dotProduct]
  refine ⟨⟨hid, hmul, fun R p => ⟨hcoe R, hinv R p⟩, fun _ _ _ _ _ _ => mul_assoc .., hnoncomm⟩,
    ⟨hpoint, hcomp, hinvPoint⟩, ⟨?_, hdot, ?_⟩, ?_, ?_⟩
  · intro R p x y
    exact congrArg Real.sqrt (hdot R p x x y)
  · intro R
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).2
  · intro R_ab R_bc R_ac p_ab p_bc p_ac h
    apply eq_of_mulVec_homogeneous_points
    intro x
    change T R_ac p_ac *ᵥ H x = (T R_ab p_ab * T R_bc p_bc) *ᵥ H x
    rw [hpoint, hcomp, h]
  · intro R_ab R_ba p_ab p_ba h
    have hleft : T R_ba p_ba * T R_ab p_ab = 1 := by
      apply eq_of_mulVec_homogeneous_points
      intro x
      change (T R_ba p_ba * T R_ab p_ab) *ᵥ H x = 1 *ᵥ H x
      rw [hcomp, h, Matrix.one_mulVec]
    exact (Matrix.inv_eq_left_inv hleft).symm

end Domains.Physics.Mechanics
