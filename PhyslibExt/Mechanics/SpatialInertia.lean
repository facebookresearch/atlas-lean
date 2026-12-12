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

-- Half the quadratic form of `diag(I, m • 1)` on `(ω, v)` is `ω ⬝ᵥ I ω / 2 + m (v ⬝ᵥ v) / 2`.
private theorem half_dotProduct_fromBlocks_mulVec (I : Matrix (Fin 3) (Fin 3) ℝ) (m : ℝ)
    (ω v : Fin 3 → ℝ) :
    1 / 2 * (Sum.elim ω v ⬝ᵥ
        fromBlocks I 0 0 (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ Sum.elim ω v) =
      1 / 2 * (ω ⬝ᵥ I *ᵥ ω) + 1 / 2 * m * (v ⬝ᵥ v) := by
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, add_zero, zero_add, smul_mulVec, one_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    smul_eq_mul]
  have hv : ∑ i, v i * (m * v i) = m * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv]
  ring

-- `diag(I, m • 1)` is positive definite when `I` is and `m > 0`.
private theorem posDef_fromBlocks {I : Matrix (Fin 3) (Fin 3) ℝ} {m : ℝ} (hI : I.PosDef)
    (hm : 0 < m) : (fromBlocks I 0 0 (m • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (IsHermitian.fromBlocks hI.1 (by simp) (PosDef.one.smul hm).1) fun x hx => ?_
  have hx' : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  have key := half_dotProduct_fromBlocks_mulVec I m (x ∘ Sum.inl) (x ∘ Sum.inr)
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
spatial inertia matrix in `{b}`, the page's `𝒢_b`, is the block-diagonal matrix `G` with blocks
`I` and `m • 1`; the spatial momentum of a body twist `𝒱_b`, the page's `𝒫_b = 𝒢_b 𝒱_b`, is
`P 𝒱_b = G *ᵥ 𝒱_b`. Then `G` is symmetric positive definite, and for every body twist
`𝒱_b = (ω_b, v_b)` the kinetic energy `½ ω_bᵀ I ω_b + ½ m ‖v_b‖₂²` equals `½ 𝒱_bᵀ 𝒢_b 𝒱_b`,
written here as `½ 𝒱_bᵀ 𝒫_b`.

Rows and columns of `G` are indexed by `Fin 3 ⊕ Fin 3`, the angular components first and the
linear ones second, so `𝒱_b = Sum.elim ω_b v_b`; `‖v_b‖₂²` is written `v_b ⬝ᵥ v_b`.
`Matrix.PosDef` includes symmetry. The data are a bare matrix and mass, not a rigid-body motion;
for a rigid-body motion with centre of mass at the origin,
`WantedExt.Physics.spatialInertia_kineticEnergy` also equates this form with the body's kinetic
energy.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press (2017), §8.2.2, Eqs. (8.32)–(8.33); R. M. Murray, Z. Li and
S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press (1994),
Chapter 4, §4.2.2, pp. 160–164. -/
theorem spatialInertiaMatrix_spatialMomentum_kineticEnergy {I : Matrix (Fin 3) (Fin 3) ℝ}
    {m : ℝ} (hI : I.PosDef) (hm : 0 < m) :
    let G : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := fromBlocks I 0 0 (m • 1)
    let P : (Fin 3 ⊕ Fin 3 → ℝ) → Fin 3 ⊕ Fin 3 → ℝ := fun V => G *ᵥ V
    G.PosDef ∧
      ∀ ω v : Fin 3 → ℝ,
        1 / 2 * (ω ⬝ᵥ I *ᵥ ω) + 1 / 2 * m * (v ⬝ᵥ v) =
          1 / 2 * (Sum.elim ω v ⬝ᵥ P (Sum.elim ω v)) :=
  ⟨posDef_fromBlocks hI hm, fun ω v => (half_dotProduct_fromBlocks_mulVec I m ω v).symm⟩

end Mechanics
