/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.FiberBundle.GrassmannLocalFrame
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Orthogonal coordinates on a real Grassmann frame bundle -/
noncomputable section
open Set Function Topology RealGrassmannian ContinuousMap
open scoped Matrix

namespace GrassmannFrame
variable {k n : ℕ}
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "V" k:arg n:arg => {v : Fin k → E n // Orthonormal ℝ v}
local notation "O" k:arg => Matrix.orthogonalGroup (Fin k) ℝ
local notation "M" n:arg k:arg => Matrix (Fin n) (Fin k) ℝ

private def fromMat (A : M n k) (h : Aᵀ * A = 1) : V k n :=
  ⟨fun j ↦ WithLp.toLp 2 (A.col j), by
    rw [orthonormal_iff_ite]; intro i j
    simpa [PiLp.inner_apply, Real.inner_apply, Matrix.mul_apply, Matrix.one_apply,
      mul_comm] using congrFun (congrFun h i) j⟩

private lemma columns_inj : Injective (columns (k := k) (n := n)) := by
  intro a b h; apply Subtype.ext; funext i; ext j
  simpa only [columns_apply] using congrFun (congrFun h j) i

private lemma mat_mul (U : O k) : U.valᵀ * U.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp U.property

public def rotate (v : V k n) (U : O k) : V k n := fromMat (columns v * U.val) (by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (columns v)ᵀ, gram_one, Matrix.one_mul, mat_mul])

public theorem rotate_columns (v : V k n) (U : O k) : columns
    (rotate v U) = columns v * U.val := by ext a i; rw [columns_apply]; rfl

public theorem rotate_plane (v : V k n) (U : O k) : plane (rotate v U) = plane v := by
  apply RealGrassmannian.ext; apply Submodule.eq_of_le_of_finrank_eq _ (by simp)
  rw [plane_span, ← Matrix.range_mulVecLin, rotate_columns, Matrix.mulVecLin_mul, plane_span,
    ← Matrix.range_mulVecLin]
  exact LinearMap.range_comp_le_range ..

public theorem rotate_mul (v : V k n) (U W : O k) : rotate (rotate v U) W = rotate v (U * W) := by
  apply columns_inj; simp only [rotate_columns, Matrix.mul_assoc]; rfl

public theorem rotate_one (v : V k n) : rotate v 1 = v := by
  apply columns_inj; rw [rotate_columns]; exact Matrix.mul_one _

public theorem continuous_rotate : Continuous (fun z : (V k n) × O k ↦ rotate z.1 z.2) := by
  apply Continuous.subtype_mk; apply continuous_pi; intro i; apply (PiLp.continuous_toLp ..).comp
  have h :=
    (continuous_columns.comp (continuous_fst (X :=
    V k n) (Y := O k))).matrix_mul (continuous_subtype_val.comp continuous_snd)
  exact continuous_pi fun j ↦ (h.matrix_elem j i)

private lemma reproduce {v w : V k n} (eq : plane w = plane v) :
    columns v * ((columns v)ᵀ * columns w) = columns w := by
  ext j i
  have hx : (columns w).col i ∈ (plane v : Submodule ℝ (Fin n → ℝ)) := by
    rw [← eq, plane_span]; exact Submodule.subset_span (mem_range_self i)
  have h' := hx; rw [plane_span, ← Matrix.range_mulVecLin] at h'
  obtain ⟨a, ha⟩ := h'
  -- Projection with the reference frame fixes every column in the common span.
  have id : columns v *ᵥ ((columns v)ᵀ *ᵥ (columns w).col i) = (columns w).col i := by
    rw [← ha, Matrix.mulVecLin_apply]; apply congrArg (columns v).mulVec
    rw [Matrix.mulVec_mulVec, gram_one, Matrix.one_mulVec]
  change (columns v * ((columns v)ᵀ * columns w)).col i j = _
  rw [Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col]; exact congrFun id j

private def readMatrix (v w : V k n) (eq : plane w = plane v) : O k :=
  ⟨(columns v)ᵀ * columns w, (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr (by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, reproduce eq,
      gram_one])⟩

/-- **Orthogonal changes of frame act freely and transitively on each span fiber.**
Two ordered orthonormal frames span the same plane exactly when a unique orthogonal
matrix takes the first frame to the second by right multiplication on its columns.

Source: Derived here for the real frame bundle in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem unique_rotation (v w : V k n) : plane w = plane v ↔ ∃! U : O k, rotate v U = w := by
  constructor
  · intro eq; refine ⟨readMatrix v w eq, ?_, ?_⟩
    · apply columns_inj; rw [rotate_columns]; exact reproduce eq
    · intro U h; apply Subtype.ext; change U.val = (columns v)ᵀ * columns w
      rw [← h, rotate_columns, ← Matrix.mul_assoc, gram_one, Matrix.one_mul]
  · rintro ⟨U, h, _⟩; rw [← h, rotate_plane]

/-- **Local orthogonal coordinates on ordered frames above the Grassmannian.**
Fix an ordered orthonormal $k$-frame $u = (u_1, \dots, u_k)$ in Euclidean $\mathbb R^n$. Its
patch is the set of $k$-planes $P$ such that the orthogonal projections of $u_1, \dots, u_k$
onto $P$ are linearly independent. For such $P$, let $s(P)$ be the frame obtained from these
projections, in this order, by normalized Gram–Schmidt. Send each ordered orthonormal
$k$-frame $v$ whose span $P$ lies in the patch to $(P, A)$, where $A$ is the $k \times k$
matrix with entries $A_{ij} = \langle s(P)_i, v_j \rangle$. This is a homeomorphism from these
frames onto the patch times $O(k)$. Its inverse sends $(P, U)$ to the frame whose column
matrix is the column matrix of $s(P)$ times $U$.

Source: Follows A. Hatcher, *Algebraic Topology*, author's online edition, §4.2,
Example 4.53, pp. 381–382, for the finite real frame-to-plane bundle
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def chart (u : V k n) : (plane ⁻¹' patch u) ≃ₜ (patch u) × O k := by
  let base (v : (plane ⁻¹' patch u)) : patch u := ⟨plane v.val, v.property⟩
  let read (v : (plane ⁻¹' patch u)) :=
    readMatrix (localFrame u (base v)) v.val (localFrame_plane u (base v)).symm
  let build (p : (patch u) × O k) : plane ⁻¹' patch u := ⟨rotate (localFrame u p.1) p.2, by
    change plane _ ∈ patch u; rw [rotate_plane, localFrame_plane]; exact p.1.property⟩
  have cb : Continuous base := (continuous_plane.comp continuous_subtype_val).subtype_mk _
  exact { toFun := fun v ↦ (base v, read v)
          invFun := build
          left_inv :=
            fun v ↦ Subtype.ext (columns_inj ((rotate_columns ..).trans (reproduce
            (localFrame_plane u (base v)).symm)))
          right_inv := by
            intro p; apply Prod.ext
            · apply Subtype.ext; exact (rotate_plane ..).trans (localFrame_plane ..)
            · have bp : base (build p) = p.1 :=
              Subtype.ext ((rotate_plane ..).trans (localFrame_plane ..))
              apply Subtype.ext
              change (columns (localFrame u (base (build p))))ᵀ * columns (rotate
                (localFrame u p.1) p.2) = p.2.val
              rw [bp, rotate_columns, ← Matrix.mul_assoc, gram_one, Matrix.one_mul]
          continuous_toFun :=
            cb.prodMk (Continuous.subtype_mk (((continuous_columns.comp
            ((localFrame u).continuous.comp cb)).matrix_transpose).matrix_mul
            (continuous_columns.comp continuous_subtype_val)) _)
          continuous_invFun :=
            (continuous_rotate.comp (((localFrame u).continuous.comp continuous_fst).prodMk
              continuous_snd)).subtype_mk _ }

public theorem chart_fst (u : V k n) (v : plane ⁻¹' patch u) :
    (chart u v).1.val = plane v.val := by rfl

public theorem chart_coordinates (u : V k n) (v : plane ⁻¹' patch u) (i j : Fin k) :
    (chart u v).2.val i j = inner ℝ ((localFrame u (chart u v).1).val i) (v.val.val j) := by
  change ((columns (localFrame u (chart u v).1))ᵀ * columns v.val) i j = _
  simp [Matrix.mul_apply, columns_apply, PiLp.inner_apply, mul_comm]

public theorem chart_restore (u : V k n) (P : patch u) (U : O k) :
    ((chart u).symm (P, U)).val = rotate (localFrame u P) U := by rfl

/-- **The real frame-to-span projection is open.**
Sending an ordered orthonormal frame in real Euclidean space to the plane it spans maps
open subsets of frames to open subsets in Grassmann graph coordinates.

Source: Derived here for the real frame bundle in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem open_plane : IsOpenMap (plane (k := k) (n := n)) := by
  intro S hS; apply isOpen_iff_mem_nhds.mpr; rintro _ ⟨v, hv, rfl⟩
  let x : patch v := ⟨plane v, patch_base v⟩
  have h : (localFrame v) ⁻¹' S ∈ nhds x :=
    (localFrame v).continuous.continuousAt (hS.mem_nhds (by rwa [localFrame_at_base]))
  have op :=
    (patch_open v).isOpenEmbedding_subtypeVal.isOpenMap _ (hS.preimage (localFrame v).continuous)
  apply Filter.mem_of_superset (op.mem_nhds (mem_image_of_mem _ (mem_of_mem_nhds h)))
  rintro _ ⟨P, hP, rfl⟩; exact ⟨localFrame v P, hP, localFrame_plane ..⟩

end GrassmannFrame
end
