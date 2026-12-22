/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.HouseholderFactorization
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

/-!
# Stripping the highest reflection index from a special orthogonal matrix

The stabilizer keeps the last unit vector fixed. Off the stabilizer, the difference
between that vector and the last column supplies the normal to the required reflection.
Composing with reflection normal to the first basis vector corrects the determinant.
-/

public noncomputable section

open Matrix Submodule WithLp MathlibExt.LinearAlgebra.Matrix.QR
open scoped RealInnerProductSpace Matrix

namespace OrthogonalCells.Reflection

variable (k : ℕ)
abbrev I := Fin (k + 2)
abbrev Vec := EuclideanSpace ℝ (I k)
abbrev Mat := Matrix (I k) (I k) ℝ
abbrev SO := Matrix.specialOrthogonalGroup (I k) ℝ
abbrev axis (i : I k) : Vec k := EuclideanSpace.single i 1
abbrev pole : Vec k := axis k (Fin.last (k + 1))

private def reflector (v : Vec k) : Mat k := householderMatrix (ofLp (‖v‖⁻¹ • v))

private lemma reflector_facts {v : Vec k} (hv : v ≠ 0) :
    reflector k v ∈ orthogonalGroup (I k) ℝ ∧ (reflector k v).det = -1 ∧
    (reflector k v).toEuclideanLin = (ℝ ∙ v)ᗮ.reflection.toLinearMap := by
  have hp : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have u : ‖toLp 2 (ofLp (‖v‖⁻¹ • v))‖ = 1 := by simp [norm_smul, hp]
  obtain ⟨_,ho,he⟩ := (householder_reflection_maps_to_first (k + 1)).1 _ u
  have hh : (reflector k v).toEuclideanLin = (ℝ ∙ v)ᗮ.reflection.toLinearMap := by
    simpa [reflector, householderMatrix, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
      (inv_ne_zero hp))] using he
  refine ⟨(mem_orthogonalGroup_iff _ _).mpr ho, ?_, hh⟩
  rw [← LinearMap.det_toLpLin 2]; change (reflector k v).toEuclideanLin.det = -1
  rw [hh, det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv]; simp

lemma axis_norm (i : I k) : ‖axis k i‖ = 1 := by simp [axis]

abbrev Sphere := {x : Vec k // ‖x‖ = 1}
abbrev Away := {x : Sphere k // x.val ≠ pole k}

private lemma axis_ne (i : I k) : axis k i ≠ 0 := fun h => by
  have e := axis_norm k i; rw [h, norm_zero] at e; norm_num at e

def factor (v : Vec k) (hv : v ≠ 0) : SO k :=
  ⟨reflector k v * reflector k (axis k 0), by
    have h := reflector_facts k hv
    have h₀ := reflector_facts k (axis_ne k 0)
    exact mem_specialOrthogonalGroup_iff.mpr ⟨(orthogonalGroup _ _).mul_mem h.1 h₀.1,
      by rw [det_mul, h.2.1, h₀.2.1]; norm_num⟩⟩

/-- **A special orthogonal section on the moving last column.** For a unit vector
$x$ different from the last axis $e$, take reflection normal to $e-x$ after reflection
normal to the first axis. The resulting matrix is special orthogonal.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.1, printed pp. 294–295, for the two-reflection
parameter of the top cell. Its normalized matrix formula here uses the given last column. -/
def sectionMatrix (x : Away k) : SO k :=
  factor k (pole k - x.val.val) (sub_ne_zero.mpr x.property.symm)

abbrev lastCol (g : SO k) : Vec k := g.val.toEuclideanLin (pole k)

lemma factor_last (v : Vec k) (hv : v ≠ 0) : lastCol k (factor k v hv) =
    (ℝ ∙ v)ᗮ.reflection (pole k) := by
  change (reflector k v * reflector k _).toEuclideanLin _ = _
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, (reflector_facts k hv).2.2,
    (reflector_facts k (axis_ne k 0)).2.2]
  have hp : pole k ∈ (ℝ ∙ axis k 0)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [axis, pole, EuclideanSpace.inner_single_left]
  rw [show (ℝ ∙ axis k 0)ᗮ.reflection.toLinearMap (pole k) = pole k from
    Submodule.reflection_mem_subspace_eq_self hp]; rfl

lemma factor_fixes_iff (v : Vec k) (hv : v ≠ 0) :
    lastCol k (factor k v hv) = pole k ↔ v (Fin.last (k + 1)) = 0 := by
  rw [factor_last, Submodule.reflection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [pole, axis, EuclideanSpace.inner_single_left]

lemma section_last (x : Away k) : lastCol k (sectionMatrix k x) = x.val.val :=
  (factor_last k _ _).trans (Submodule.reflection_sub ((axis_norm k _).trans x.val.property.symm))

lemma last_norm (g : SO k) : ‖lastCol k g‖ = 1 := by
  have hg := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp g.property).1
  have hd := congrArg (fun M : Mat k => M (Fin.last _) (Fin.last _)) hg
  have hcol : lastCol k g = toLp 2 (g.val.col (Fin.last _)) := by
    simp [lastCol, axis, pole, Matrix.toLpLin_apply]
  rw [hcol]; apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simpa [Matrix.mul_apply, dotProduct, Matrix.col] using hd

abbrev Fixed := {g : SO k // lastCol k g = pole k}
abbrev Moving := {g : SO k // lastCol k g ≠ pole k}

private lemma mul_last (g h : SO k) : lastCol k (g*h) = g.val.toEuclideanLin (lastCol k h) := by
  change (g.val * h.val).toEuclideanLin _ = _; rw [Matrix.toLpLin_mul_same]; rfl

private def lastPoint (g : Moving k) : Away k := ⟨⟨_, last_norm k g.val⟩, g.property⟩

private lemma strip_fixed (g : Moving k) :
    lastCol k ((sectionMatrix k (lastPoint k g))⁻¹ * g.val) = pole k := by
  let s := sectionMatrix k (lastPoint k g)
  have h : lastCol k g.val = lastCol k s := (section_last k (lastPoint k g)).symm
  change lastCol k (s⁻¹*g.val) = _; rw [mul_last, h, ← mul_last, inv_mul_cancel]
  change (1 : Mat k).toEuclideanLin _ = _; rw [Matrix.toLpLin_one]; rfl

private def stripEquiv : Moving k ≃ Away k × Fixed k where
  toFun g := ⟨lastPoint k g, ⟨_, strip_fixed k g⟩⟩
  invFun := fun (x,h) => ⟨sectionMatrix k x * h.val, by
    rw [mul_last, h.property]; change lastCol k (sectionMatrix k x) ≠ pole k
    rw [section_last]; exact x.property⟩
  left_inv g := Subtype.ext (mul_inv_cancel_left ..)
  right_inv := by
    rintro ⟨x,h⟩
    have e : lastCol k (sectionMatrix k x * h.val) = x.val.val := by
      rw [mul_last, h.property]; exact section_last k x
    apply Prod.ext
    · exact Subtype.ext (Subtype.ext e)
    · apply Subtype.ext
      change (sectionMatrix k _)⁻¹ * (sectionMatrix k x * h.val) = h.val
      have hx : lastPoint k ⟨sectionMatrix k x * h.val, by rw [e]; exact x.property⟩ = x :=
        Subtype.ext (Subtype.ext e)
      rw [hx, inv_mul_cancel_left]

private lemma continuous_section : Continuous (sectionMatrix k) := by
  have hd : Continuous (fun x : Away k => pole k - x.val.val) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val)
  have hn := hd.norm.inv₀ fun x => norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.property.symm)
  have hu := (PiLp.continuous_ofLp 2 (fun _ : I k => ℝ)).comp (hn.smul hd)
  have hm : Continuous (fun x : Away k => reflector k (pole k - x.val.val)) := by
    apply continuous_matrix; intro i j
    change Continuous (fun x : Away k => (1 : Mat k) i j - 2 *
      (ofLp (‖pole k - x.val.val‖⁻¹ • (pole k - x.val.val)) i *
        ofLp (‖pole k - x.val.val‖⁻¹ • (pole k - x.val.val)) j))
    exact continuous_const.sub (continuous_const.mul
      (((continuous_apply i).comp hu).mul ((continuous_apply j).comp hu)))
  exact (hm.matrix_mul continuous_const).subtype_mk _

private lemma continuous_last : Continuous (lastCol k) := by
  change Continuous (fun g : SO k => toLp 2 (g.val *ᵥ ofLp (pole k)))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)

/-- **Highest-index chart on the moving part of the special orthogonal group.** On the
open set of rotations moving the last axis, the last column and the residual stabilizing
rotation give a homeomorphism onto the punctured unit sphere times the axis stabilizer.
This is not a product chart over the entire sphere.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.1, printed p. 295. -/
def movingChart : Moving k ≃ₜ Away k × Fixed k where
  toEquiv := stripEquiv k
  continuous_toFun := by
    have hc : Continuous (lastPoint k) := (((continuous_last k).comp
      continuous_subtype_val).subtype_mk _).subtype_mk _
    have hs := continuous_subtype_val.comp ((continuous_section k).comp hc)
    apply hc.prodMk
    exact ((hs.matrix_transpose.matrix_mul (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun z : Away k × Fixed k => (sectionMatrix k z.1).val) :=
      continuous_subtype_val.comp ((continuous_section k).comp continuous_fst)
    exact ((h.matrix_mul (continuous_subtype_val.comp (continuous_subtype_val.comp
      continuous_snd))).subtype_mk _).subtype_mk _

lemma movingChart_column (g : Moving k) : ((movingChart k g).1).val.val = lastCol k g.val := by rfl

lemma movingChart_factor (g : Moving k) : sectionMatrix k (movingChart k g).1 *
    (movingChart k g).2.val = g.val := congrArg Subtype.val ((movingChart k).symm_apply_apply g)

lemma isOpen_moving : IsOpen {g : SO k | lastCol k g ≠ pole k} :=
  isOpen_ne_fun (continuous_last k) continuous_const

abbrev normalWord (v : ℕ → {x : Vec k // x ≠ 0}) (l : List ℕ) : SO k :=
  (l.map fun i => factor k (v i).val (v i).property).prod

lemma fixed_word (v : ℕ → {x : Vec k // x ≠ 0}) (l : List ℕ)
    (h : ∀ i ∈ l, (v i).val (Fin.last (k + 1)) = 0) : lastCol k (normalWord k v l) = pole k := by
  induction l with
  | nil => change (1 : Mat k).toEuclideanLin _ = _; rw [Matrix.toLpLin_one]; rfl
  | cons i l ih =>
    change lastCol k (factor k _ _ * normalWord k v l) = _
    rw [mul_last, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact (factor_fixes_iff k _ _).mpr (h i List.mem_cons_self)

/-- **Detection of the highest moving reflection in a cell word.** If the first normal
has nonzero last coordinate and all subsequent normals have last coordinate zero, the
product moves the last axis. Its last column is exactly that of the first factor, so the
top cell is detected before computing the residual word in the stabilizer.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.1, printed p. 295, for detection of the
highest admissible index by the last column. -/
theorem highest_factor (v : ℕ → {x : Vec k // x ≠ 0}) (i : ℕ) (l : List ℕ)
    (hi : (v i).val (Fin.last (k + 1)) ≠ 0) (hl : ∀ j ∈ l, (v j).val (Fin.last (k + 1)) = 0) :
    lastCol k (normalWord k v (i::l)) = lastCol k (factor k (v i).val (v i).property) ∧
      lastCol k (normalWord k v (i::l)) ≠ pole k := by
  change lastCol k (factor k _ _ * normalWord k v l) = _ ∧ _
  have h : lastCol k (normalWord k v (i::l)) = lastCol k (factor k (v i).val (v i).property) := by
    change lastCol k (factor k _ _ * normalWord k v l) = _; rw [mul_last, fixed_word k v l hl]
  exact ⟨h, h ▸ fun e => hi ((factor_fixes_iff k _ _).mp e)⟩

end OrthogonalCells.Reflection
