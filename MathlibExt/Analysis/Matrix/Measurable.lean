/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Star.Real

/-!
# Measurability of positive definite matrices and matrix inversion

This module provides Borel measurability of the set of real positive definite
matrices over a finite index type, and Borel measurability of matrix inversion.

## Main results

* `measurableSet_posDef`: Borel measurability of the positive definite matrices when ι is finite.
* `measurable_matrix_inv`: measurability of matrix inversion.
-/

@[expose] public section

namespace MathlibExt.Analysis.Matrix.Measurable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The set of real positive definite matrices over a finite index type is Borel
measurable. -/
theorem measurableSet_posDef [Finite ι] : MeasurableSet {A : Matrix ι ι ℝ | A.PosDef} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  have heq : {A : Matrix ι ι ℝ | A.PosDef} =
      {A : Matrix ι ι ℝ | A.PosSemidef} ∩ {A : Matrix ι ι ℝ | A.det ≠ 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      have hps := Matrix.PosDef.posSemidef h
      exact ⟨hps, (Matrix.PosSemidef.posDef_iff_det_ne_zero hps).mp h⟩
    · intro h
      exact (Matrix.PosSemidef.posDef_iff_det_ne_zero h.1).mpr h.2
  rw [heq]
  exact isClosed_setOfPred_posSemidef.measurableSet.inter
    (isOpen_ne_fun continuous_id.matrix_det continuous_const).measurableSet

/-- Matrix inversion on `Matrix ι ι ℝ` is Borel measurable. -/
theorem measurable_matrix_inv : Measurable (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  have hdet : Measurable (Matrix.det : Matrix ι ι ℝ → ℝ) :=
    Continuous.measurable continuous_id.matrix_det
  have hadj : Measurable (Matrix.adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    Continuous.measurable continuous_id.matrix_adjugate
  have hinv : (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun A => (Matrix.det A)⁻¹ • Matrix.adjugate A := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv]
  exact (measurable_inv.comp hdet).smul hadj

end MathlibExt.Analysis.Matrix.Measurable
