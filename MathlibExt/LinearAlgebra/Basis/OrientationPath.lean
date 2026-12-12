/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Topology.UnitInterval
import MathlibExt.LinearAlgebra.Matrix.TransvectionGeneration
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Continuous deformation of real bases

Two finite ordered bases have the same orientation exactly when the vectors of one can move
continuously to those of the other without ever ceasing to form a basis. The forward direction
uses generation of the real special linear group by transvections.
-/

@[expose] public section

namespace Module.Basis

open Matrix unitInterval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Lift a matrix-valued path through nonsingular matrices to a path in the general linear group.
private theorem joined_of_matrix_path {g h : GL ι ℝ} (p : I → Matrix ι ι ℝ) (hp : Continuous p)
    (hn : ∀ t, (p t).det ≠ 0) (h0 : p 0 = g.val) (h1 : p 1 = h.val) : Joined g h := by
  let q (t : I) := GeneralLinearGroup.mkOfDetNeZero (p t) (hn t)
  refine ⟨⟨⟨q, Units.continuous_iff.mpr ⟨hp, ?_⟩⟩, Units.ext h0, Units.ext h1⟩⟩
  simp only [Matrix.coe_units_inv]
  apply continuous_iff_continuousAt.mpr
  intro t
  have hi : ContinuousAt Ring.inverse (p t).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hn t)
  exact (continuousAt_matrix_inv _ hi).comp hp.continuousAt

private theorem specialLinear_le_pathComponentOne :
    (SpecialLinearGroup.toGL : SpecialLinearGroup ι ℝ →* GL ι ℝ).range ≤
      Subgroup.pathComponentOne (GL ι ℝ) := by
  rw [GeneralLinearGroup.range_toGL_eq_closure_transvections, Subgroup.closure_le]
  rintro g ⟨i, j, c, hij, -, hg⟩
  apply joined_of_matrix_path (fun t ↦ Matrix.transvection i j ((t : ℝ) * c))
  · apply continuous_matrix
    intro k l
    change Continuous fun t : I ↦ (1 : Matrix ι ι ℝ) k l +
      (if i = k ∧ j = l then (t : ℝ) * c else 0)
    split_ifs <;> fun_prop
  · intro t
    simp [Matrix.det_transvection_of_ne _ _ hij]
  · simp
  · simpa using hg.symm

private theorem joined_one_of_det_pos (g : GL ι ℝ) (hg : 0 < g.val.det) : Joined 1 g := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hn =>
    have h : g = 1 := GeneralLinearGroup.ext fun i ↦ isEmptyElim i
    rw [h]
  | inr hn =>
    -- Vary one diagonal entry from 1 to det(g); what remains has determinant one.
    let j := Classical.choice hn
    let a (t : I) := 1 - (t : ℝ) + (t : ℝ) * g.val.det
    have ha (t : I) : 0 < a t := by
      by_cases h : (t : ℝ) = 0
      · simp [a, h]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2)
          (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm h)) hg)
    let D (t : I) := diagonal fun i : ι ↦ if i = j then a t else 1
    have hD (t : I) : (D t).det = a t := by simp [D, det_diagonal, Finset.prod_ite_eq']
    let d := GeneralLinearGroup.mkOfDetNeZero (D 1) ((hD 1).symm ▸ (ha 1).ne')
    have hd : Joined 1 d := by
      apply joined_of_matrix_path D
      · apply Continuous.matrix_diagonal
        apply continuous_pi
        intro i
        by_cases h : i = j
        · simp only [ite_eq_left h, a]
          fun_prop
        · simp only [ite_eq_right h]
          exact continuous_const
      · intro t
        rw [hD]
        exact (ha t).ne'
      · simp [D, a, diagonal_one]
      · rfl
    have hdg : (d⁻¹ * g).val.det = 1 := by
      have hd' : d.val.det = g.val.det := by
        change (D 1).det = _
        rw [hD]
        simp [a]
      rw [Units.val_mul, Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv, hd',
        Ring.inverse_eq_inv, inv_mul_cancel₀ hg.ne']
    have hs : d⁻¹ * g ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup ι ℝ →* GL ι ℝ).range :=
      ⟨⟨(d⁻¹ * g).val, hdg⟩, Units.ext rfl⟩
    have hj : Joined 1 (d⁻¹ * g) := specialLinear_le_pathComponentOne hs
    simpa using hd.mul hj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem map_toLin'_apply_basis (b : Basis ι ℝ E) (g : GL ι ℝ) (i : ι) :
    (b.map (GeneralLinearGroup.toLin' b g).toLinearEquiv) i = ∑ j, g j i • b j := by
  rw [Basis.map_apply, GeneralLinearGroup.toLin'_apply, Fintype.linearCombination_apply]
  simp [Basis.repr_self, Matrix.mulVec, dotProduct, Finsupp.single_apply]

/-- **Continuous deformation of bases and orientation.** For two bases $b$ and $c$ of a
finite-dimensional real normed space, indexed by the same finite set, their orientations agree
if and only if there is a family of bases $p(t)$ for $0\le t\le1$ with $p(0)=b$, $p(1)=c$,
and each basis vector $p(t)_i$ depending continuously on $t$.

Source: B. C. Hall, *An Elementary Introduction to Groups and Representations*, lecture notes,
arXiv:math-ph/0005032v1 (2000), Ch. 2, Proposition 2.10, printed p. 18
(https://arxiv.org/pdf/math-ph/0005032v1#page=24), identifies the two path components of
the real general linear group in positive dimension by the sign of the determinant. The
formulation for orientations of finite labeled bases, including empty bases, is derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §6.3. -/
theorem orientation_eq_iff_exists_continuous_family (b c : Basis ι ℝ E) :
    b.orientation = c.orientation ↔
      ∃ p : I → Basis ι ℝ E, p 0 = b ∧ p 1 = c ∧ ∀ i, Continuous (fun t ↦ p t i) := by
  rw [Basis.orientation_eq_iff_det_pos]
  constructor
  · intro h
    let g := GeneralLinearGroup.mkOfDetNeZero (b.toMatrix c)
      (by simpa [Basis.det_apply] using h.ne')
    obtain ⟨γ⟩ := joined_one_of_det_pos g h
    let p (t : I) := b.map (GeneralLinearGroup.toLin' b (γ t)).toLinearEquiv
    refine ⟨p, ?_, ?_, ?_⟩
    · ext i
      simp [p, γ.source]
    · ext i
      rw [show p 1 i = _ from map_toLin'_apply_basis b (γ 1) i, γ.target]
      exact b.sum_toMatrix_smul_self c i
    · intro i
      simp_rw [p, map_toLin'_apply_basis]
      exact continuous_finsetSum _ fun j _ ↦
        ((Units.continuous_val.comp γ.continuous).matrix_elem j i).smul continuous_const
  · rintro ⟨p, h0, h1, hp⟩
    let d (t : I) := b.det (p t)
    have hd : Continuous d := (b.continuous_toMatrix.comp (continuous_pi hp)).matrix_det
    have hstart : d 0 = 1 := by dsimp [d]; rw [h0]; exact b.det_self
    have hfinish : d 1 = b.det c := by simp [d, h1]
    by_contra! hneg
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hd
      (show 0 ∈ Set.Icc (d 1) (d 0) by simp [hstart, hfinish, hneg])
    exact (b.isUnit_det (p t)).ne_zero ht

end Module.Basis
