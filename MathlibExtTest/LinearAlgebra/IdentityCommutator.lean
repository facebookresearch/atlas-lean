/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.IdentityCommutator
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Module LinearMap Polynomial Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace IdentityCommutatorTest

noncomputable section

private abbrev F := ZMod 2
private def q : F[X] := X ^ 2 + X + 1
private abbrev cyclic (f : F[X]) := (_i : Fin 1) → F[X] ⧸ Ideal.span ({f} : Set F[X])
private def mulX (f : F[X]) : End F (cyclic f) := Algebra.lsmul F F (cyclic f) (X : F[X])
private def presentation (f : F[X]) : AEval' (mulX f) ≃ₗ[F[X]] cyclic f :=
  LinearEquiv.ofAEval (mulX f) (LinearEquiv.refl F _) (fun _ => rfl)

-- A nonsplit quadratic over F₂ has nonzero derivative, but its square has zero derivative.
-- Multiplication by X on the second quotient therefore has an identity commutator, unlike
-- multiplication by X on the first, even though both dimensions are multiples of two.
example : Irreducible q ∧
    (∃ D : End F (cyclic (q ^ 2)), D * mulX (q ^ 2) - mulX (q ^ 2) * D = 1) ∧
    ¬ ∃ D : End F (cyclic q), D * mulX q - mulX q * D = 1 := by
  have hdeg : q.natDegree = 2 := by
    simp [q, natDegree_add_eq_left_of_natDegree_lt]
  have hir : Irreducible q := irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) (by
    intro a
    change q.eval a ≠ 0
    simp only [q, eval_add, eval_pow, eval_X, eval_one]
    fin_cases a <;> decide)
  refine ⟨hir, ?_, ?_⟩
  · apply (End.exists_identityCommutator_iff_of_cyclicPresentation (mulX (q ^ 2))
      (fun _ : Fin 1 => q ^ 2) (presentation _)).mpr
    intro i
    simp [derivative_pow, CharTwo.two_eq_zero]
  · rw [End.exists_identityCommutator_iff_of_cyclicPresentation (mulX q)
      (fun _ : Fin 1 => q) (presentation _)]
    intro h
    have hx := h 0
    simp [q, derivative_pow, CharTwo.two_eq_zero] at hx

-- The total dimension 4 is zero in F₂ in both examples. Only the individual block sizes decide.
private abbrev dimA : Fin 2 → ℕ := ![2, 2]
private abbrev dimB : Fin 3 → ℕ := ![2, 1, 1]
private abbrev J {k : ℕ} (s : Fin k → ℕ) : End F ((Σ i, Fin (s i)) → F) :=
  (blockDiagonal' (fun i => jordanBlock (s i) (0 : F))).mulVecLin

private theorem jordanCriterion {k : ℕ} (s : Fin k → ℕ) :
    (∃ D, D * J s - J s * D = 1) ↔ ∀ i, 2 ∣ s i := by
  let b := Pi.basisFun F (Σ i, Fin (s i))
  have hc := End.exists_identityCommutator_iff_of_jordanBasis (J s) s (fun _ => 0) b
    (toMatrix_toLin b b _)
  simpa [ringChar.eq F 2] using hc

example : (∃ D, D * J dimA - J dimA * D = 1) ∧ ¬ ∃ D, D * J dimB - J dimB * D = 1 := by
  rw [jordanCriterion, jordanCriterion]
  constructor
  · intro i; fin_cases i <;> decide
  · intro h; exact (by decide : ¬ 2 ∣ dimB 1) (h 1)

-- In characteristic zero the trace of the identity rules out every positive-dimensional case,
-- even for a nonsplit operator.
example {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (T : End K V) : ¬ ∃ D, D * T - T * D = 1 := by
  rintro ⟨D, hD⟩
  have ht := congrArg (LinearMap.trace K V) hD
  rw [map_sub, LinearMap.trace_mul_comm K D, sub_self, LinearMap.trace_one] at ht
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := V)).ne') ht.symm

-- In dimension zero the identity is zero and the invariant-factor list may be empty.
example {K : Type*} [Field K] (T : End K (Fin 0 → K)) : ∃ D, D * T - T * D = 1 := by
  apply (End.exists_identityCommutator_iff_invariantFactors T).mpr
  refine ⟨0, Fin.elim0, (fun i => i.elim0), (fun i => i.elim0), ⟨?_⟩, (fun i => i.elim0)⟩
  have : Subsingleton (AEval' T) := (AEval'.of T).symm.injective.subsingleton
  exact LinearEquiv.ofSubsingleton _ _

end
end IdentityCommutatorTest
