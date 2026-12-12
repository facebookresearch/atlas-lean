/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.Block

/-!
# Spatial inertia matrix and rigid-body kinetic energy

For a rigid body of mass `m` with rotational inertia tensor `I` about its center of mass, the
spatial inertia matrix in a body frame at the center of mass is the block-diagonal matrix
`diag(I, m • 1)`, indexed by `Fin 3 ⊕ Fin 3` (angular block first, then linear). It is
positive definite when `I` is and `m > 0`, and its quadratic form on a body twist `(ω, v)` is
twice the kinetic energy `ω ⬝ᵥ I ω / 2 + m (v ⬝ᵥ v) / 2`. The single statement is
`Mechanics.spatialInertiaMatrix_spatialMomentum_kineticEnergy`.

## References

* K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
  University Press (2017), §8.2.2, Eqs. (8.32)–(8.33).
* R. M. Murray, Z. Li and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*,
  CRC Press (1994), Chapter 4, §4.2.2, pp. 160–164.
-/

@[expose] public section

open Matrix

namespace Mechanics

/-- **Spatial inertia matrix.** For a rigid body of mass `m` and rotational inertia tensor
`I : Matrix (Fin 3) (Fin 3) ℝ` expressed in a body frame `{b}` whose origin is the center of mass,
the `6 × 6` spatial inertia matrix in `{b}` is the block-diagonal matrix
`𝒢_b = [[I, 0], [0, m • 1]]`. Rows and columns are indexed by `Fin 3 ⊕ Fin 3`: the left summand
carries the angular components and the right summand the linear ones, so a body twist
`𝒱_b = (ω_b, v_b)` is the vector `Sum.elim ω_b v_b`.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press (2017), §8.2.2, Eqs. (8.32)–(8.33); R. M. Murray, Z. Li and
S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press (1994),
Chapter 4, §4.2.2, pp. 160–164. -/
def spatialInertiaMatrix (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  fromBlocks I 0 0 (m • 1)

/-- **Spatial momentum.** The spatial momentum of a body twist `𝒱_b` is `𝒫_b = 𝒢_b 𝒱_b`, for the
spatial inertia matrix `𝒢_b = spatialInertiaMatrix I m`. -/
def spatialMomentum (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ) (V : Fin 3 ⊕ Fin 3 → ℝ) :
    Fin 3 ⊕ Fin 3 → ℝ :=
  spatialInertiaMatrix I m *ᵥ V

-- Half the quadratic form of `𝒢_b` on `(ω, v)` is `ω ⬝ᵥ I ω / 2 + m (v ⬝ᵥ v) / 2`.
theorem half_dotProduct_spatialInertiaMatrix_mulVec (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ)
    (ω v : Fin 3 → ℝ) :
    1 / 2 * (Sum.elim ω v ⬝ᵥ spatialInertiaMatrix I m *ᵥ Sum.elim ω v) =
      1 / 2 * (ω ⬝ᵥ I *ᵥ ω) + 1 / 2 * m * (v ⬝ᵥ v) := by
  simp only [spatialInertiaMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, add_zero, zero_add, smul_mulVec, one_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    smul_eq_mul]
  have hv : ∑ i, v i * (m * v i) = m * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv]
  ring

-- `𝒢_b` is positive definite when `I` is and `m > 0`.
theorem posDef_spatialInertiaMatrix {I : Matrix (Fin 3) (Fin 3) ℝ} {m : ℝ} (hI : I.PosDef)
    (hm : 0 < m) : (spatialInertiaMatrix I m).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (IsHermitian.fromBlocks hI.1 (by simp) (PosDef.one.smul hm).1) fun x hx => ?_
  have hx' : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  have key := half_dotProduct_spatialInertiaMatrix_mulVec I m (x ∘ Sum.inl) (x ∘ Sum.inr)
  rw [← hx'] at key
  rw [star_trivial]
  have hω := hI.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  rw [star_trivial] at hω
  by_cases h0 : x ∘ Sum.inl = 0
  · have hv : x ∘ Sum.inr ≠ 0 := by
      intro hv
      exact hx (by rw [hx', h0, hv]; ext i; cases i <;> rfl)
    have hvv : 0 < x ∘ Sum.inr ⬝ᵥ x ∘ Sum.inr := by
      have := (PosDef.one (n := Fin 3) (R := ℝ)).dotProduct_mulVec_pos hv
      simpa using this
    nlinarith [mul_pos hm hvv]
  · have hpos := hI.dotProduct_mulVec_pos h0
    rw [star_trivial] at hpos
    have hvv : 0 ≤ x ∘ Sum.inr ⬝ᵥ x ∘ Sum.inr := by
      have := (PosDef.one (n := Fin 3) (R := ℝ)).posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      simpa using this
    nlinarith [mul_nonneg hm.le hvv]

/-- **Spatial inertia matrix and rigid-body kinetic energy.** Let a rigid body have mass `m > 0`
and symmetric positive-definite rotational inertia tensor `I : Matrix (Fin 3) (Fin 3) ℝ`
(`I.PosDef`), expressed in a body frame `{b}` whose origin is the center of mass. Its `6 × 6`
spatial inertia matrix in `{b}` is `𝒢_b = spatialInertiaMatrix I m`, the block-diagonal matrix
`[[I, 0], [0, m • 1]]`, and the spatial momentum of a body twist `𝒱_b` is
`𝒫_b = spatialMomentum I m 𝒱_b = 𝒢_b 𝒱_b`. Then `𝒢_b` is symmetric positive definite, and for
every body twist `𝒱_b = (ω_b, v_b)` the kinetic energy `½ ω_bᵀ I ω_b + ½ m ‖v_b‖₂²` equals
`½ 𝒱_bᵀ 𝒢_b 𝒱_b`.

Rows and columns are indexed by `Fin 3 ⊕ Fin 3`, angular components first, so
`𝒱_b = Sum.elim ω_b v_b`; `‖v_b‖₂²` is written `v_b ⬝ᵥ v_b`. `Matrix.PosDef` includes symmetry.
The data are a bare matrix and mass, not a rigid-body motion; for a rigid-body motion with centre
of mass at the origin, `WantedExt.Physics.spatialInertia_kineticEnergy` also equates this form
with the body's kinetic energy.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press (2017), §8.2.2, Eqs. (8.32)–(8.33); R. M. Murray, Z. Li and
S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press (1994),
Chapter 4, §4.2.2, pp. 160–164. -/
theorem spatialInertiaMatrix_spatialMomentum_kineticEnergy {I : Matrix (Fin 3) (Fin 3) ℝ}
    {m : ℝ} (hI : I.PosDef) (hm : 0 < m) :
    spatialInertiaMatrix I m = fromBlocks I 0 0 (m • 1) ∧
      (∀ V : Fin 3 ⊕ Fin 3 → ℝ, spatialMomentum I m V = spatialInertiaMatrix I m *ᵥ V) ∧
      (spatialInertiaMatrix I m).PosDef ∧
      ∀ ω v : Fin 3 → ℝ,
        1 / 2 * (ω ⬝ᵥ I *ᵥ ω) + 1 / 2 * m * (v ⬝ᵥ v) =
          1 / 2 * (Sum.elim ω v ⬝ᵥ spatialInertiaMatrix I m *ᵥ Sum.elim ω v) :=
  ⟨rfl, fun _ => rfl, posDef_spatialInertiaMatrix hI hm,
    fun ω v => (half_dotProduct_spatialInertiaMatrix_mulVec I m ω v).symm⟩

end Mechanics
