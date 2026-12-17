/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SparseMoment
public import MathlibExt.LinearAlgebra.Matrix.Hankel
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Semidefinite lifts for sparse moments

The two Hankel inequalities for consecutive moments are due to K. Schmüdgen, *The Moment
Problem* (2017), Theorems 10.1 and 10.2, as cited in Theorem 4.1 of Rosen, Scholten and
Vinzant, [arXiv:2012.14467v1](https://arxiv.org/abs/2012.14467v1). Their Corollary 4.2 gives
the three linear projections below.
The ordinary and decreasing maps use *shifted* exponents: omitting this shift need not give
a closed image. The epigraph matrix is the Schur complement description used in §4.
-/

@[expose] public section

namespace SparseMoment

open Matrix

/-- The two positive semidefinite Hankel conditions on consecutive moments through degree `d`.
Only entries with index at most `d` occur in either parity; the zero extension just makes
`Matrix.hankelFin` applicable to a finite coordinate vector. -/
def hausdorffPSD (d : ℕ) (m : ↥(Finset.Iic d) → ℝ) : Prop :=
  let s (j : ℕ) := if h : j ≤ d then m ⟨j, Finset.mem_Iic.mpr h⟩ else 0
  let e := d / 2
  if Even d then
    (hankelFin (e + 1) s).PosSemidef ∧ (hankelFin e (fun j => s (j+1) - s (j+2))).PosSemidef
  else
    (hankelFin (e + 1) (fun j => s (j+1))).PosSemidef ∧
      (hankelFin (e + 1) (fun j => s j - s (j+1))).PosSemidef

/-- Linear maps from consecutive to sparse coordinates: shifted monomials for ordinary
moments (`none`), their scaled versions for decreasing densities, and prefix averages for
increasing densities. The input has coordinates from zero through `max A`, inclusive. -/
noncomputable def momentProjection (A : Finset ℕ) (hA : A.Nonempty) (dir : Option Direction) :
    ((Finset.Iic (A.max' hA) : Finset ℕ) → ℝ) →ₗ[ℝ] (A → ℝ) :=
  LinearMap.pi fun a =>
    let q : Finset.Iic (A.max' hA) := ⟨a.val - A.min' hA,
      Finset.mem_Iic.mpr ((Nat.sub_le _ _).trans (A.le_max' _ a.property))⟩
    match dir with
    | none => LinearMap.proj q
    | some .decreasing => ((a.val : ℝ) + 1)⁻¹ • LinearMap.proj q
    | some .increasing => ((a.val : ℝ) + 1)⁻¹ •
        ∑ j : Finset.Iic (A.max' hA), if j.val ≤ a.val then LinearMap.proj j else 0

/-- The affine block matrix with top-left entry `t`, off-diagonal row `y`, and identity
bottom-right block. Its positive semidefiniteness expresses `∑ i, (y i)^2 ≤ t`. -/
noncomputable def distancePencil {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) (t : ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  let B : Matrix Unit ι ℝ := fun _ i => y i
  fromBlocks (fun _ _ => t) B Bᴴ 1

/-- Schur complementation turns the distance epigraph into a single affine matrix inequality. -/
theorem distancePencil_posSemidef_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) (t : ℝ) :
    (distancePencil y t).PosSemidef ↔ ∑ i, y i ^ 2 ≤ t := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => t
  let B : Matrix Unit ι ℝ := Matrix.of fun _ i => y i
  let _ : Invertible (1 : Matrix ι ι ℝ) := ⟨1, one_mul _, one_mul _⟩
  change (fromBlocks A B Bᴴ (1 : Matrix ι ι ℝ)).PosSemidef ↔ _
  refine (PosDef.fromBlocks₂₂ A B (D := (1 : Matrix ι ι ℝ)) PosDef.one).trans ?_
  let s := t - ∑ i, y i ^ 2
  have he : A - B * (1 : Matrix ι ι ℝ)⁻¹ * Bᴴ = diagonal (fun _ => s) := by
    ext i j
    cases i; cases j
    simp [s, A, B, Matrix.mul_apply, sq]
  rw [he, posSemidef_diagonal_iff]
  simp [s, sub_nonneg]

/-- Minimizing squared Euclidean distance over a set `T` has exactly the same optimal values as
minimizing `t` over its lifted epigraph. For `T` the linear image of the consecutive Hankel
spectrahedron, this gives an SDP with linear objective. No minimizer is assumed to exist. -/
theorem isLeast_squaredDistance_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Set (ι → ℝ)) (p : ι → ℝ) (t : ℝ) :
    IsLeast ((fun v : ι → ℝ => ∑ i, (v i - p i) ^ 2) '' T) t ↔
      IsLeast {u : ℝ | ∃ v ∈ T, (distancePencil (v - p) u).PosSemidef} t := by
  let q (v : ι → ℝ) := ∑ i, (v i - p i) ^ 2
  have h (v : ι → ℝ) (u : ℝ) : (distancePencil (v - p) u).PosSemidef ↔ q v ≤ u :=
    distancePencil_posSemidef_iff _ _
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hl⟩
    refine ⟨⟨v, hv, (h ..).2 le_rfl⟩, ?_⟩
    rintro u ⟨w, hw, hu⟩
    have hvw : q v ≤ q w := hl ⟨w, hw, rfl⟩
    exact hvw.trans ((h w u).1 hu)
  · rintro ⟨⟨v, hv, hu⟩, hl⟩
    have lb {w} (hw : w ∈ T) : t ≤ q w := hl ⟨w, hw, (h ..).2 le_rfl⟩
    refine ⟨⟨v, hv, ((h v t).1 hu).antisymm (lb hv)⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact lb hw

end SparseMoment
