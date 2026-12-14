/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.HermiteSignature
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.NormNum

namespace HermiteSignatureTest
open Polynomial Finset
private noncomputable abbrev Q (p q : ℝ[X]) := ((Algebra.traceForm ℝ (AdjoinRoot p)).compLeft
  (Algebra.lmul ℝ (AdjoinRoot p) (AdjoinRoot.mk p q))).toQuadraticMap
private noncomputable abbrev signature (p q : ℝ[X]) : ℤ :=
  (sigPos (Q p q) : ℤ) - sigNeg (Q p q)

-- One triple real root and two nonreal roots. Counting repeated real roots would give -3.
example : signature (X ^ 3 * (X ^ 2 + 1)) (X - 1) = -1 := by
  let p : ℝ[X] := X ^ 3 * (X ^ 2 + 1)
  have mon : p.Monic := (monic_X_pow 3).mul (monic_X_pow_add (by norm_num))
  have roots : p.roots.toFinset = {0} := by
    ext r
    simp only [Multiset.mem_toFinset, mem_roots mon.ne_zero, IsRoot.def, p, eval_mul,
      eval_pow, eval_X, eval_add, eval_one, mul_eq_zero, mem_singleton]
    constructor
    · rintro (h | h)
      · by_contra ne; exact pow_ne_zero 3 ne h
      · nlinarith [sq_nonneg r]
    · rintro rfl; simp
  have h := hermite_traceForm_signature p (X - 1) mon
  change signature p (X - 1) = _ at h
  rw [roots] at h; norm_num [filter_singleton] at h; exact h

-- In the dual numbers, the class of X is not zero, but its whole trace pairing vanishes.
example : let p : ℝ[X] := X ^ 2
    let ε := AdjoinRoot.mk p X
    ε ≠ 0 ∧ ∀ y, Algebra.trace ℝ (AdjoinRoot p) (ε * y) = 0 := by
  dsimp only
  refine ⟨AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow 2) X_ne_zero (by simp), ?_⟩
  intro y
  have nilp : IsNilpotent (AdjoinRoot.mk (X ^ 2 : ℝ[X]) X) :=
    ⟨2, by rw [← map_pow, AdjoinRoot.mk_self]⟩
  exact (Algebra.isNilpotent_trace_of_isNilpotent (R := ℝ)
    ((Commute.all _ y).isNilpotent_mul_right nilp)).eq_zero

-- A weight that vanishes on the only root contributes neither sign.
example : signature (X ^ 2) X = 0 := by
  have h := hermite_traceForm_signature (X ^ 2) X (monic_X_pow 2)
  change signature (X ^ 2) X = _ at h
  norm_num [roots_X_pow, filter_singleton] at h; exact h

end HermiteSignatureTest
