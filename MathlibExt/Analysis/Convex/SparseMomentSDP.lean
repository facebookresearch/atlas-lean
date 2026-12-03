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

The consecutive-moment description has two Hankel matrix inequalities. It and the three
linear maps below are from Rosen, Scholten and Vinzant,
[arXiv:2012.14467v1](https://arxiv.org/abs/2012.14467v1), Theorem 4.1 and Corollary 4.2.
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

/-- Minimizing squared Euclidean distance on a linear image has exactly the same optimal
values as minimizing the scalar `t` on the lifted epigraph. In particular, taking `S` to
be the consecutive Hankel spectrahedron and `L` a moment projection gives an SDP with a
linear objective. This equivalence does not require or assume existence of a minimizer. -/
theorem isLeast_squaredDistance_iff {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [DecidableEq ι] (S : Set E) (L : E →ₗ[ℝ] (ι → ℝ)) (p : ι → ℝ) (t : ℝ) :
    IsLeast ((fun v : ι → ℝ => ∑ i, (v i - p i) ^ 2) '' (L '' S)) t ↔
      IsLeast {u : ℝ | ∃ x ∈ S, (distancePencil (L x - p) u).PosSemidef} t := by
  let q (x : E) := ∑ i, (L x i - p i) ^ 2
  have h (x : E) (u : ℝ) : (distancePencil (L x - p) u).PosSemidef ↔ q x ≤ u :=
    distancePencil_posSemidef_iff _ _
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hl⟩
    refine ⟨⟨x, hx, (h ..).2 le_rfl⟩, ?_⟩
    rintro u ⟨y, hy, hu⟩
    have hxy : q x ≤ q y := hl ⟨L y, ⟨y, hy, rfl⟩, rfl⟩
    exact hxy.trans ((h y u).1 hu)
  · rintro ⟨⟨x, hx, hu⟩, hl⟩
    have lb {y : E} (hy : y ∈ S) : t ≤ q y := hl ⟨y, hy, (h ..).2 le_rfl⟩
    refine ⟨⟨L x, ⟨x, hx, rfl⟩, ((h x t).1 hu).antisymm (lb hx)⟩, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact lb hy

end SparseMoment
