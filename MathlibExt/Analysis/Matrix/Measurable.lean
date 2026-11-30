/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurability of positive definite matrices and matrix inversion

This module provides Borel measurability of the set of real positive definite
matrices over a finite index type, and Borel measurability of matrix inversion.

## Main results

* `measurableSet_posDef`: Borel measurability of the positive definite matrices.
* `measurable_matrix_inv`: measurability of matrix inversion.
-/

@[expose] public section

namespace MathlibExt.Analysis.Matrix.Measurable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem continuous_fst_dot_mulVec {ι : Type*} [Fintype ι] :
    Continuous fun q : (ι → ℝ) × Matrix ι ι ℝ =>
      dotProduct q.1 (Matrix.mulVec q.2 q.1) :=
  continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)

private theorem isClosed_setOf_isHermitian {ι : Type*} :
    IsClosed {A : Matrix ι ι ℝ | A.IsHermitian} := by
  have heq : {A : Matrix ι ι ℝ | A.IsHermitian} =
      ⋂ (i : ι) (j : ι), {A : Matrix ι ι ℝ | A i j = A j i} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [Matrix.IsHermitian.ext_iff]
    constructor
    · intro h i j
      have h3 := h i j
      simp only [star_trivial] at h3
      exact h3.symm
    · intro h i j
      simp only [star_trivial]
      exact (h i j).symm
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((continuous_apply j).comp (continuous_apply i))
      ((continuous_apply i).comp (continuous_apply j))

private theorem isOpen_setOf_forall_dotProduct_pos {ι : Type*} [Fintype ι] :
    IsOpen {A : Matrix ι ι ℝ |
      ∀ x : ι → ℝ, x ≠ 0 → 0 < dotProduct x (Matrix.mulVec A x)} := by
  have heq : {A : Matrix ι ι ℝ |
        ∀ x : ι → ℝ, x ≠ 0 → 0 < dotProduct x (Matrix.mulVec A x)} =
      {A : Matrix ι ι ℝ | ∀ u ∈ Metric.sphere (0 : ι → ℝ) 1,
        0 < dotProduct u (Matrix.mulVec A u)} := by
    ext A
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h u hu
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, Metric.mem_sphere, dist_self] at hu
        simp at hu
      exact h u hu0
    · intro h x hx0
      have hc0 : dist x 0 ≠ 0 := dist_ne_zero.mpr hx0
      have hcpos : 0 < dist x 0 := lt_of_le_of_ne dist_nonneg (Ne.symm hc0)
      have hcu : dist ((dist x 0)⁻¹ • x) 0 = 1 := by
        have hle : dist ((dist x 0)⁻¹ • x) 0 ≤ 1 := by
          rw [dist_pi_le_iff zero_le_one]
          intro b
          simp only [Pi.zero_apply]
          rw [Real.dist_0_eq_abs (((dist x 0)⁻¹ • x) b), Pi.smul_apply,
            smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg hcpos.le]
          have hcb : |x b| ≤ dist x 0 := by
            have h0 := (dist_pi_le_iff hcpos.le).mp le_rfl b
            simp only [Pi.zero_apply, Real.dist_0_eq_abs (x b)] at h0
            exact h0
          have hnn : (0 : ℝ) ≤ (dist x 0)⁻¹ := le_of_lt (inv_pos.mpr hcpos)
          have hle2 := mul_le_mul_of_nonneg_left hcb hnn
          rw [inv_mul_cancel₀ hc0] at hle2
          exact hle2
        have hnge : ¬ dist ((dist x 0)⁻¹ • x) 0 < 1 := by
          intro hcon
          have hall : ∀ b, dist (((dist x 0)⁻¹ • x) b) 0 < 1 :=
            (dist_pi_lt_iff zero_lt_one).mp hcon
          have hall2 : ∀ b, |x b| < dist x 0 := by
            intro b
            have hb := hall b
            rw [Real.dist_0_eq_abs (((dist x 0)⁻¹ • x) b), Pi.smul_apply,
              smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg hcpos.le] at hb
            have h2 : (dist x 0) * ((dist x 0)⁻¹ * |x b|) < (dist x 0) * 1 :=
              mul_lt_mul_of_pos_left hb hcpos
            rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul, mul_one] at h2
            exact h2
          have hcon2 : dist x 0 < dist x 0 :=
            (dist_pi_lt_iff hcpos).mpr (fun b => by
              rw [Pi.zero_apply, Real.dist_0_eq_abs (x b)]
              exact hall2 b)
          exact ne_of_lt hcon2 rfl
        exact le_antisymm hle (le_of_not_gt hnge)
      have huS : ((dist x 0)⁻¹ • x) ∈ Metric.sphere (0 : ι → ℝ) 1 :=
        Metric.mem_sphere.mpr hcu
      have hpos := h _ huS
      have hdecomp : x = (dist x 0) • ((dist x 0)⁻¹ • x) := by
        rw [← mul_smul, mul_inv_cancel₀ hc0, one_smul]
      have hc2 : (0 : ℝ) < (dist x 0) ^ 2 := sq_pos_of_ne_zero hc0
      have hscale : dotProduct ((dist x 0) • ((dist x 0)⁻¹ • x))
          (Matrix.mulVec A ((dist x 0) • ((dist x 0)⁻¹ • x))) =
          (dist x 0) ^ 2 * dotProduct ((dist x 0)⁻¹ • x)
            (Matrix.mulVec A ((dist x 0)⁻¹ • x)) := by
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]
        ring
      rw [hdecomp, hscale]
      exact mul_pos hc2 hpos
  rw [heq, isOpen_iff_mem_nhds]
  intro A₀ hA₀
  simp only [Set.mem_ofPred_eq] at hA₀
  have hn : IsOpen {q : (ι → ℝ) × Matrix ι ι ℝ |
      0 < dotProduct q.1 (Matrix.mulVec q.2 q.1)} :=
    isOpen_lt continuous_const continuous_fst_dot_mulVec
  have hsub : Set.prod (Metric.sphere (0 : ι → ℝ) 1) ({A₀} : Set (Matrix ι ι ℝ)) ⊆
      {q : (ι → ℝ) × Matrix ι ι ℝ |
        0 < dotProduct q.1 (Matrix.mulVec q.2 q.1)} := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hq
    rw [Set.mem_singleton_iff] at hq2
    simp only [Set.mem_ofPred_eq]
    rw [hq2]
    exact hA₀ _ hq1
  obtain ⟨U, V, htube⟩ :=
    generalized_tube_lemma (isCompact_sphere _ _) isCompact_singleton hn hsub
  obtain ⟨hVo, hsU, htV, hUV⟩ := htube.2
  refine Filter.mem_of_superset (hVo.mem_nhds (htV rfl)) ?_
  intro A hA
  simp only [Set.mem_ofPred_eq]
  intro u hu
  have h2 := hUV (Set.mk_mem_prod (hsU hu) hA)
  simpa only [Set.mem_ofPred_eq] using h2

omit [Fintype ι] [DecidableEq ι] in
/-- The set of real positive definite matrices over a finite index type is Borel
measurable. -/
theorem measurableSet_posDef [Finite ι] : MeasurableSet {A : Matrix ι ι ℝ | A.PosDef} := by
  let _ft : Fintype ι := Fintype.ofFinite ι
  have heq : {A : Matrix ι ι ℝ | A.PosDef} =
      {A : Matrix ι ι ℝ | A.IsHermitian} ∩
        {A : Matrix ι ι ℝ | ∀ x : ι → ℝ,
          x ≠ 0 → 0 < dotProduct x (Matrix.mulVec A x)} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · intro h
      exact ⟨h.1, fun x hx => by simpa only [star_trivial] using h.2 hx⟩
    · intro h
      exact ⟨h.1, fun x hx => by simpa only [star_trivial] using h.2 x hx⟩
  rw [heq]
  exact isClosed_setOf_isHermitian.measurableSet.inter
    isOpen_setOf_forall_dotProduct_pos.measurableSet

/-- Matrix inversion on `Matrix ι ι ℝ` is Borel measurable. -/
theorem measurable_matrix_inv : Measurable (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  have hdet : Measurable (Matrix.det : Matrix ι ι ℝ → ℝ) :=
    Continuous.measurable continuous_id.matrix_det
  have hadj : Measurable (Matrix.adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
    apply Continuous.measurable
    apply continuous_matrix
    intro i j
    simp only [Matrix.adjugate_apply]
    exact (continuous_id.matrix_updateRow j continuous_const).matrix_det
  have hinv : (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) =
      fun A => (Matrix.det A)⁻¹ • Matrix.adjugate A := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv]
  exact (measurable_inv.comp hdet).smul hadj

end MathlibExt.Analysis.Matrix.Measurable
