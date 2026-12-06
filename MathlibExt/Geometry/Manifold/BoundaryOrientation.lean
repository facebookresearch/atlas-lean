/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.IsManifold.InteriorBoundaryManifold
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Outward-first orientation of the boundary

The outward-first convention reads the sign of a boundary frame by placing an outward
transverse vector before the tangential vectors. In half-space coordinates, expansion along
the normal row separates this sign from the tangential determinant.
-/

namespace EuclideanHalfSpace

open Filter Matrix Set
open scoped Manifold Topology

private abbrev HalfSpaceCoords (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private lemma inward_mem_posTangentConeAt {n : ℕ} {x v : HalfSpaceCoords n} (hx : x 0 = 0)
    (hv : 0 ≤ v 0) : v ∈ posTangentConeAt {z : HalfSpaceCoords n | 0 ≤ z 0} x := by
  apply mem_posTangentConeAt_of_frequently_mem
  apply Filter.Eventually.frequently
  filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with t ht
  change 0 ≤ (x + t • v) 0
  simpa [hx] using mul_nonneg ht.le hv

private lemma positive_normal_quotient {n : ℕ} {x : HalfSpaceCoords n}
    {f : HalfSpaceCoords n → HalfSpaceCoords n} {D : HalfSpaceCoords n →L[ℝ] HalfSpaceCoords n}
    (hx : x 0 = 0) (hfx : f x 0 = 0)
    (hD : HasFDerivWithinAt f D {z : HalfSpaceCoords n | 0 ≤ z 0} x)
    (hsurj : Function.Surjective D)
    (hmaps : ∀ᶠ z in 𝓝[{z : HalfSpaceCoords n | 0 ≤ z 0}] x, 0 ≤ f z 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : HalfSpaceCoords n, D u 0 = a * u 0 := by
  let π : HalfSpaceCoords n →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd := π.hasFDerivAt.comp_hasFDerivWithinAt x hD
  have hmin : IsLocalMinOn (π ∘ f) {z : HalfSpaceCoords n | 0 ≤ z 0} x := by
    filter_upwards [hmaps] with z hz
    simpa [Function.comp_def, π, hfx] using hz
  have hnonneg (u : HalfSpaceCoords n) (hu : 0 ≤ u 0) : 0 ≤ D u 0 := by
    exact hmin.hasFDerivWithinAt_nonneg hd (inward_mem_posTangentConeAt hx hu)
  have hkernel (u : HalfSpaceCoords n) (hu : u 0 = 0) : D u 0 = 0 := by
    apply le_antisymm _ (hnonneg u hu.ge)
    have hn : 0 ≤ (-u) 0 := by simp [hu]
    simpa using hnonneg (-u) hn
  let e : HalfSpaceCoords n := EuclideanSpace.single 0 1
  have he : e 0 = 1 := by simp [e]
  have hfactor (u : HalfSpaceCoords n) : D u 0 = D e 0 * u 0 := by
    have hw : (u - u 0 • e) 0 = 0 := by simp [he]
    have hz := hkernel (u - u 0 • e) hw
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hz
    exact (sub_eq_zero.mp hz).trans (mul_comm _ _)
  refine ⟨D e 0, ?_, hfactor⟩
  by_contra! hnonpos
  have hz : D e 0 = 0 := le_antisymm hnonpos (hnonneg e (by simp [he]))
  obtain ⟨u, hu⟩ := hsurj e
  have h := hfactor u
  simp [hu, hz, he] at h

private lemma chart_transition_positive_normal {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    {p x y : M} (hp : (𝓡∂ (n + 1)).IsBoundaryPoint p)
    (hx : p ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source)
    (hy : p ∈ (chartAt (EuclideanHalfSpace (n + 1)) y).source) :
    ∃ a : ℝ, 0 < a ∧ ∀ u : HalfSpaceCoords n,
      (fderivWithin ℝ ((𝓡∂ (n + 1)).extendCoordChange
          (chartAt (EuclideanHalfSpace (n + 1)) x) (chartAt (EuclideanHalfSpace (n + 1)) y))
          (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x p) u) 0 = a * u 0 := by
  let I := 𝓡∂ (n + 1)
  let e := chartAt (EuclideanHalfSpace (n + 1)) x
  let e' := chartAt (EuclideanHalfSpace (n + 1)) y
  let f := I.extendCoordChange e e'
  let z := e.extend I p
  change ∃ a : ℝ, 0 < a ∧ ∀ u : HalfSpaceCoords n,
    (fderivWithin ℝ f (range I) z u) 0 = a * u 0
  have he := IsManifold.subset_maximalAtlas (I := I) (n := 1) (chart_mem_atlas _ x)
  have he' := IsManifold.subset_maximalAtlas (I := I) (n := 1) (chart_mem_atlas _ y)
  have hzs : z ∈ f.source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hx, hy⟩
  have hzr : z ∈ range I := ⟨e p, rfl⟩
  have hz0 : z 0 = 0 := extChartAt_apply_zero_of_isBoundaryPoint hx hp
  have hfz : f z = e'.extend I p := by
    have hxe : p ∈ (e.extend I).source := by simpa [OpenPartialHomeomorph.extend_source] using hx
    change e'.extend I ((e.extend I).symm (e.extend I p)) = e'.extend I p
    rw [(e.extend I).left_inv hxe]
  have hfz0 : f z 0 = 0 := hfz ▸ extChartAt_apply_zero_of_isBoundaryPoint hy hp
  have hs : f.source ∈ 𝓝[range I] z := I.extendCoordChange_source_mem_nhdsWithin hzs
  have hm : ∀ᶠ w in 𝓝[range I] z, 0 ≤ (f w) 0 := by
    filter_upwards [hs] with w hw
    have ht := f.map_source hw
    rw [I.extendCoordChange_target] at ht
    rcases ht with ⟨a, _, ha⟩
    exact ha ▸ a.property
  let D := fderivWithin ℝ f f.source z
  have hdv := (I.contDiffOn_extendCoordChange he he' z hzs).differentiableWithinAt one_ne_zero
  have hd : HasFDerivWithinAt f D (range I) z :=
    hdv.hasFDerivWithinAt.mono_of_mem_nhdsWithin hs
  have hinv := I.isInvertible_fderivWithin_extendCoordChange one_ne_zero he he' hzs
  have hsame := hd.fderivWithin (I.uniqueDiffOn z hzr)
  rw [hsame]
  exact positive_normal_quotient hz0 hfz0
    (by simpa only [I, range_modelWithCornersEuclideanHalfSpace] using hd)
    hinv.surjective (by simpa only [I, range_modelWithCornersEuclideanHalfSpace] using hm)

private noncomputable def dropNormal (n : ℕ) :
    HalfSpaceCoords n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n => EuclideanSpace.proj i.succ)

private noncomputable def insertTangent (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] HalfSpaceCoords n :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases 0 fun i : Fin n => EuclideanSpace.proj i))

private lemma dropNormal_eq_boundaryCoords {n : ℕ} (w : HalfSpaceCoords n) :
    dropNormal n w = boundaryCoords w := rfl

private lemma insertTangent_eq_ofBoundaryCoords {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    insertTangent n w = ofBoundaryCoords w := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [insertTangent]
  · simp [insertTangent]

private lemma insertTangent_single {n : ℕ} (i : Fin n) :
    insertTangent n (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i.succ 1 := by
  rw [insertTangent_eq_ofBoundaryCoords]
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.succ_ne_zero]
  · simp [PiLp.single_apply]

private lemma boundary_transition_hasFDerivAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    {p x y : (𝓡∂ (n + 1)).boundary M}
    (hx : (p : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (x : M)).source)
    (hy : (p : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (y : M)).source) :
    let I := 𝓡∂ (n + 1)
    let f := I.extendCoordChange (chartAt (EuclideanHalfSpace (n + 1)) (x : M))
      (chartAt (EuclideanHalfSpace (n + 1)) (y : M))
    let D := fderivWithin ℝ f (range I) (extChartAt I (x : M) (p : M))
    HasFDerivAt ((boundaryChartAt x).symm ≫ₕ boundaryChartAt y)
      ((dropNormal n).comp (D.comp (insertTangent n))) (boundaryChartAt x p) := by
  dsimp only
  let I := 𝓡∂ (n + 1)
  let e := chartAt (EuclideanHalfSpace (n + 1)) (x : M)
  let e' := chartAt (EuclideanHalfSpace (n + 1)) (y : M)
  let f := I.extendCoordChange e e'
  let D := fderivWithin ℝ f (range I) (e.extend I (p : M))
  let u := boundaryChartAt x p
  let c := (boundaryChartAt x).symm ≫ₕ boundaryChartAt y
  change HasFDerivAt c ((dropNormal n).comp (D.comp (insertTangent n))) u
  have hu : insertTangent n u = e.extend I (p : M) := by
    change insertTangent n (boundaryChartAt x p) = e.extend I (p : M)
    rw [insertTangent_eq_ofBoundaryCoords, boundaryChartAt_apply,
      ofBoundaryCoords_boundaryCoords (extChartAt_apply_zero_of_isBoundaryPoint hx p.property)]
    rfl
  have he := IsManifold.subset_maximalAtlas (I := I) (n := 1) (chart_mem_atlas _ (x : M))
  have he' := IsManifold.subset_maximalAtlas (I := I) (n := 1) (chart_mem_atlas _ (y : M))
  have hdv :=
    (I.contDiffWithinAt_extendCoordChange' he he' hx hy).differentiableWithinAt one_ne_zero
  have hd : HasFDerivWithinAt f D (range I) (e.extend I (p : M)) := hdv.hasFDerivWithinAt
  have hmem : ∀ᶠ w in 𝓝 u, insertTangent n w ∈ range I :=
    Filter.Eventually.of_forall fun w => by
      rw [insertTangent_eq_ofBoundaryCoords]
      exact ofBoundaryCoords_mem_range w
  have hinner := hd.comp_hasFDerivAt_of_eq u (insertTangent n).hasFDerivAt hmem hu.symm
  have houter := (dropNormal n).hasFDerivAt.comp u hinner
  have hx' : p ∈ (boundaryChartAt x).source := by
    rw [boundaryChartAt_source]
    exact hx
  have hy' : p ∈ (boundaryChartAt y).source := by
    rw [boundaryChartAt_source]
    exact hy
  have hcu : u ∈ c.source := by
    change boundaryChartAt x p ∈ ((boundaryChartAt x).symm ≫ₕ boundaryChartAt y).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(boundaryChartAt x).map_source hx', ?_⟩
    change (boundaryChartAt x).symm (boundaryChartAt x p) ∈ (boundaryChartAt y).source
    rwa [(boundaryChartAt x).left_inv hx']
  refine houter.congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hcu] with w hw
  change ((boundaryChartAt x).symm ≫ₕ boundaryChartAt y) w =
    dropNormal n (f (insertTangent n w))
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, boundaryChartAt_apply,
    dropNormal_eq_boundaryCoords, insertTangent_eq_ofBoundaryCoords]
  change w ∈ ((boundaryChartAt x).symm ≫ₕ boundaryChartAt y).source at hw
  rw [OpenPartialHomeomorph.trans_source] at hw
  rw [coe_boundaryChartAt_symm hw.1]
  rfl

private lemma det_normal_first {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h : ∀ j : Fin n, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h]

private lemma det_normal_last {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h : ∀ j : Fin n, A (Fin.last n) j.succ = 0) :
    A.det = (-1 : ℝ) ^ n * A (Fin.last n) 0 *
      (A.submatrix (Fin.last n).succAbove Fin.succ).det := by
  rw [Matrix.det_succ_row A (Fin.last n), Fin.sum_univ_succ]
  simp [h]

private lemma det_pos_iff_of_neg_normal {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h : ∀ j : Fin n, A 0 j.succ = 0) (hv : A 0 0 < 0) :
    0 < A.det ↔ (A.submatrix Fin.succ Fin.succ).det < 0 := by
  rw [det_normal_first A h]
  constructor
  · intro hpos
    by_contra! hnonneg
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hv.le hnonneg)) hpos
  · exact mul_pos_of_neg_of_neg hv

private lemma chart_transition_det_factor {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    {p x y : (𝓡∂ (n + 1)).boundary M}
    (hx : (p : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (x : M)).source)
    (hy : (p : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (y : M)).source) :
    let I := 𝓡∂ (n + 1)
    let f := I.extendCoordChange (chartAt (EuclideanHalfSpace (n + 1)) (x : M))
      (chartAt (EuclideanHalfSpace (n + 1)) (y : M))
    let D := fderivWithin ℝ f (range I) (extChartAt I (x : M) (p : M))
    let T := fderiv ℝ ((boundaryChartAt x).symm ≫ₕ boundaryChartAt y) (boundaryChartAt x p)
    ∃ a : ℝ, 0 < a ∧ (∀ u : HalfSpaceCoords n, D u 0 = a * u 0) ∧
      (Matrix.of fun i j : Fin (n + 1) => D (EuclideanSpace.single j 1) i).det =
        a * (Matrix.of fun i j : Fin n => T (EuclideanSpace.single j 1) i).det := by
  dsimp only
  let I := 𝓡∂ (n + 1)
  let f := I.extendCoordChange (chartAt (EuclideanHalfSpace (n + 1)) (x : M))
    (chartAt (EuclideanHalfSpace (n + 1)) (y : M))
  let D := fderivWithin ℝ f (range I) (extChartAt I (x : M) (p : M))
  let T := fderiv ℝ ((boundaryChartAt x).symm ≫ₕ boundaryChartAt y) (boundaryChartAt x p)
  let A := Matrix.of fun i j : Fin (n + 1) => D (EuclideanSpace.single j 1) i
  let B := Matrix.of fun i j : Fin n => T (EuclideanSpace.single j 1) i
  change ∃ a : ℝ, 0 < a ∧ (∀ u : HalfSpaceCoords n, D u 0 = a * u 0) ∧ A.det = a * B.det
  obtain ⟨a, ha, hcoord⟩ := chart_transition_positive_normal p.property hx hy
  change ∀ u : HalfSpaceCoords n, D u 0 = a * u 0 at hcoord
  have hminor : A.submatrix Fin.succ Fin.succ = B := by
    have hT : T = (dropNormal n).comp (D.comp (insertTangent n)) :=
      (boundary_transition_hasFDerivAt hx hy).fderiv
    ext i j
    change D (EuclideanSpace.single j.succ 1) i.succ = T (EuclideanSpace.single j 1) i
    rw [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      insertTangent_single, dropNormal_eq_boundaryCoords, boundaryCoords_apply]
  refine ⟨a, ha, hcoord, ?_⟩
  have hz (j : Fin n) : A 0 j.succ = 0 := by
    change D (EuclideanSpace.single j.succ 1) 0 = 0
    rw [hcoord]
    simp [Fin.succ_ne_zero]
  have h00 : A 0 0 = a := by
    change D (EuclideanSpace.single 0 1) 0 = a
    rw [hcoord]
    simp
  rw [det_normal_first A hz, h00, hminor]

private lemma det_augmented_frame {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin (n + 1) → ℝ) (hv : v 0 < 0) :
    let A := Matrix.of fun i j : Fin (n + 1) =>
      Fin.cases (v i) (fun k => Fin.cases 0 (fun l => B l k) i) j
    A.det = v 0 * B.det ∧ (0 < A.det ↔ B.det < 0) := by
  dsimp only
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
    Fin.cases (v i) (fun k => Fin.cases 0 (fun l => B l k) i) j
  change A.det = v 0 * B.det ∧ (0 < A.det ↔ B.det < 0)
  have hrow (j : Fin n) : A 0 j.succ = 0 := by simp [A]
  have hB : A.submatrix Fin.succ Fin.succ = B := by
    ext i j
    simp [A]
  have h00 : A 0 0 = v 0 := by simp [A]
  exact ⟨by rw [det_normal_first A hrow, h00, hB], by
    rw [← hB]; exact det_pos_iff_of_neg_normal A hrow (h00 ▸ hv)⟩

private lemma det_last_standard (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) =>
      Fin.cases (if i = Fin.last n then -1 else 0)
        (fun k : Fin n => if i = k.castSucc then 1 else 0) j :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = (-1 : ℝ) ^ (n + 1) := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
    Fin.cases (if i = Fin.last n then -1 else 0)
      (fun k : Fin n => if i = k.castSucc then 1 else 0) j
  change A.det = _
  have hrow (j : Fin n) : A (Fin.last n) j.succ = 0 := by
    simp [A, Ne.symm (Fin.castSucc_ne_last j)]
  have hminor : A.submatrix (Fin.last n).succAbove Fin.succ = 1 := by
    ext i j
    simp [A, Matrix.one_apply]
  have h0 : A (Fin.last n) 0 = -1 := by simp [A]
  rw [det_normal_last A hrow, h0, hminor, Matrix.det_one, mul_one, pow_succ]

/-- The outward-first orientation in real half-space charts. A boundary chart transition has
exactly the determinant sign of the ambient transition: the derivative on the normal quotient
is multiplication by a strictly positive scalar, and the boundary derivative is the tangential
block. Thus the orientation rule agrees on overlaps of oriented charts. In a positively oriented
ambient chart with first coordinate inward, a tangential frame is positive for the induced
orientation precisely when its coordinate determinant is negative. Any vector with negative
normal coordinate gives the same rule; no metric or orthogonality condition on that vector is
needed.

The last two clauses use the standard positively oriented ambient basis: the first-coordinate
half-space has sign `-1`, and the last-coordinate half-space has sign `(-1) ^ (n + 1)`, where the
ambient dimension is `n + 1`. In dimension one the tangential determinant is the empty determinant
`1`, so the augmented determinant is just the normal coordinate. -/
public lemma outward_first_boundary_orientation {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M] :
    (∀ (p x y : (𝓡∂ (n + 1)).boundary M),
      (p : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (x : M)).source →
      (p : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (y : M)).source →
      let I := 𝓡∂ (n + 1)
      let f := I.extendCoordChange (chartAt (EuclideanHalfSpace (n + 1)) (x : M))
        (chartAt (EuclideanHalfSpace (n + 1)) (y : M))
      let D := fderivWithin ℝ f (range I) (extChartAt I (x : M) (p : M))
      let T := fderiv ℝ ((boundaryChartAt x).symm ≫ₕ boundaryChartAt y) (boundaryChartAt x p)
      ∃ a : ℝ, 0 < a ∧ (∀ u : EuclideanSpace ℝ (Fin (n + 1)), D u 0 = a * u 0) ∧
        (Matrix.of fun i j : Fin (n + 1) => D (EuclideanSpace.single j 1) i).det =
          a * (Matrix.of fun i j : Fin n => T (EuclideanSpace.single j 1) i).det) ∧
    (∀ (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin (n + 1) → ℝ), v 0 < 0 →
      let A := Matrix.of fun i j : Fin (n + 1) =>
        Fin.cases (v i) (fun k => Fin.cases 0 (fun l => B l k) i) j
      A.det = v 0 * B.det ∧ (0 < A.det ↔ B.det < 0)) ∧
    (Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin n => 1))).det = -1 ∧
    (Matrix.of fun i j : Fin (n + 1) =>
      Fin.cases (if i = Fin.last n then -1 else 0)
        (fun k : Fin n => if i = k.castSucc then 1 else 0) j :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = (-1 : ℝ) ^ (n + 1) := by
  exact ⟨fun _ _ _ hx hy => chart_transition_det_factor hx hy, det_augmented_frame,
    by simp [Matrix.det_diagonal, Fin.prod_univ_succ], det_last_standard n⟩

end EuclideanHalfSpace
