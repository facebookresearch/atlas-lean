/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The logical unitaries of a code form a group

For a code given by an orthogonal projector on a finite-dimensional complex Hilbert space,
the unitaries that preserve its range form a closed subgroup of the unitary group.

## References

* Bryan Eastin and Emanuel Knill, *Restrictions on Transversal Encoded Quantum Gate Sets*,
  Phys. Rev. Lett. 102 (2009), 110502, Lemma 1 and the closedness argument in Lemma 2.
  https://doi.org/10.1103/PhysRevLett.102.110502
-/

public section

open Matrix
open scoped Matrix

namespace MathlibExt.QuantumInformation.Finite

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The logical unitaries of a code form a group.** For a finite index type with decidable
 equality and an orthogonal projector `P` (`Pᴴ = P` and `P * P = P`) on the corresponding
 complex coordinate space, there is a subgroup of the unitary group whose members are exactly
 the unitaries `U` with `P * U * P = U * P`. It is closed in the topology inherited from the
 matrix entries, both in the unitary group and as a subset of all matrices. This is Lemma 1
 and the closedness part of Lemma 2 of Bryan Eastin and Emanuel Knill (2009). -/
theorem exists_closed_logicalUnitarySubgroup (P : Matrix n n ℂ) (hP : Pᴴ = P)
    (hPP : P * P = P) :
    ∃ H : Subgroup (Matrix.unitaryGroup n ℂ),
      (∀ U : Matrix.unitaryGroup n ℂ,
        U ∈ H ↔ P * (U : Matrix n n ℂ) * P = (U : Matrix n n ℂ) * P) ∧
      IsClosed (H : Set (Matrix.unitaryGroup n ℂ)) ∧
      IsClosed (Subtype.val '' (H : Set (Matrix.unitaryGroup n ℂ))) := by
  let H : Subgroup (Matrix.unitaryGroup n ℂ) :=
    { carrier := {U | P * (U : Matrix n n ℂ) * P = (U : Matrix n n ℂ) * P}
      one_mem' := by
        change P * (1 : Matrix n n ℂ) * P = 1 * P
        simpa only [mul_one, one_mul] using hPP
      mul_mem' := by
        intro U V hU hV
        let A : Matrix n n ℂ := U
        let B : Matrix n n ℂ := V
        change P * A * P = A * P at hU
        change P * B * P = B * P at hV
        change P * (A * B) * P = (A * B) * P
        calc
          P * (A * B) * P = (P * A) * (P * B * P) := by
            rw [hV]
            simp only [mul_assoc]
          _ = (P * A * P) * (B * P) := by simp only [mul_assoc]
          _ = (A * B) * P := by
            rw [hU]
            simp only [mul_assoc]
            rw [← mul_assoc P, hV]
      inv_mem' := by
        intro U hU
        let A : Matrix n n ℂ := U
        change P * A * P = A * P at hU
        change P * Aᴴ * P = Aᴴ * P
        -- Extend the restriction of `A` to the code by the identity on its complement.
        let Q : Matrix n n ℂ := 1 - P
        let B := A * P + Q
        have hp : IsStarProjection P := isStarProjection_iff'.2 ⟨hPP, hP⟩
        have hQP : Q * P = 0 := hp.one_sub_mul_self
        have hQQ : Q * Q = Q := hp.one_sub.isIdempotentElem
        have hQh : Qᴴ = Q := hp.one_sub.isSelfAdjoint.star_eq
        have hQA : Q * (A * P) = 0 := by
          rw [show Q = 1 - P from rfl, sub_mul, one_mul, ← mul_assoc, hU, sub_self]
        have hAQ : (P * Aᴴ) * Q = 0 := by
          simpa only [conjTranspose_mul, hP, hQh, conjTranspose_zero] using
            congrArg Matrix.conjTranspose hQA
        have hA : Aᴴ * A = 1 := Unitary.coe_star_mul_self U
        have hAP : (P * Aᴴ) * (A * P) = P := by
          rw [mul_assoc, ← mul_assoc Aᴴ, hA, one_mul, hPP]
        have hBh : Bᴴ = P * Aᴴ + Q := by
          simp only [B, conjTranspose_add, conjTranspose_mul, hP, hQh]
        have hB : Bᴴ * B = 1 := by
          rw [hBh]
          simp only [B, add_mul, mul_add, hAP, hQA, hAQ, hQQ, zero_add, add_zero, Q,
            add_sub_cancel]
        -- A left inverse of a finite square complex matrix is also a right inverse.
        have hBright : B * Bᴴ = 1 := mul_eq_one_comm.mp hB
        have hBP : B * P = A * P := by
          simp only [B, add_mul, mul_assoc, hPP, hQP, add_zero]
        have hBstarP : Bᴴ * P = P * Aᴴ * P := by rw [hBh, add_mul, hQP, add_zero]
        have hback : A * (P * Aᴴ * P) = P := calc
          _ = (B * P) * (Aᴴ * P) := by rw [hBP]; simp only [mul_assoc]
          _ = (B * Bᴴ) * P := by rw [mul_assoc B Bᴴ, hBstarP]; simp only [mul_assoc]
          _ = P := by rw [hBright, one_mul]
        simpa only [← mul_assoc, hA, one_mul] using congrArg (Aᴴ * ·) hback }
  have hzero : (H : Set (Matrix.unitaryGroup n ℂ)) =
      {U : Matrix.unitaryGroup n ℂ | (1 - P) * (U : Matrix n n ℂ) * P = 0} := by
    ext U
    change P * (U : Matrix n n ℂ) * P = (U : Matrix n n ℂ) * P ↔
      (1 - P) * (U : Matrix n n ℂ) * P = 0
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero, eq_comm]
  have hclosed : IsClosed (H : Set (Matrix.unitaryGroup n ℂ)) := by
    rw [hzero]
    exact isClosed_eq ((continuous_const.mul continuous_subtype_val).mul continuous_const)
      continuous_const
  have hunitary : IsClosed (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := isClosed_unitary
  exact ⟨H, fun _ => Iff.rfl, hclosed, hunitary.isClosedEmbedding_subtypeVal.isClosedMap _ hclosed⟩

end MathlibExt.QuantumInformation.Finite
