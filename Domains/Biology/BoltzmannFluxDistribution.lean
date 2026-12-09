/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Boltzmann flux distributions and entropy-based information cost

On a nonempty flux polytope of dimension `D ≥ 1`, the Boltzmann density, its mean
growth, entropy and information cost. The feasible set is compact and convex with
positive finite intrinsic volume; continuous functions on it are integrable, the
partition function is positive, and the normalized density integrates to one.

Source: D. De Martino, A. M. C. Andersson, T. Bergmiller, C. C. Guet and G. Tkačik,
"Statistical mechanics for metabolic networks during steady state growth",
Nature Communications 9 (2018), 2988, Methods, Eqs. (5)–(10),
https://doi.org/10.1038/s41467-018-05417-9. -/

open Matrix

namespace Domains.Biology.BoltzmannFluxDistribution

open MeasureTheory
open MathlibExt.Biology.Dynamics.SystemsBiology

/-- A nonempty flux polytope contains a ball in its affine span. -/
private theorem exists_ball_subset_preimage {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → ℝ)
    (hP : (fbaFeasible S l u 0).Nonempty) :
    ∃ (y0 : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)) (eps : ℝ), 0 < eps ∧
      Metric.ball y0 eps ⊆ ((↑) : affineSpan ℝ ((WithLp.ofLp :
        EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → _) ⁻¹'
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0) := by
  have hconv : Convex ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_preimage] at hx hy ⊢
    have h1 : Convex ℝ {v : Fin n → ℝ | S *ᵥ v = 0} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have hlin : S *ᵥ (a • x + b • y) = a • (S *ᵥ x) + b • (S *ᵥ y) := by
        rw [← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply]
        rw [map_add, map_smul, map_smul]
      rw [hlin, hx, hy, smul_zero, smul_zero, add_zero]
    have h2 : Convex ℝ (Set.Icc l u) := convex_Icc l u
    have hK : Convex ℝ (fbaFeasible S l u 0) := by
      have heq : fbaFeasible S l u 0 = {v : Fin n → ℝ | S *ᵥ v = 0} ∩ Set.Icc l u := by
        ext v
        simp [fbaFeasible, Set.mem_Icc]
      rw [heq]
      exact h1.inter h2
    have hlin : (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (a • x + b • y) =
        a • (WithLp.ofLp x) + b • (WithLp.ofLp y) := by
      have h1 : (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) =
          ⇑(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) := by
        rw [WithLp.coe_linearEquiv]
      rw [h1, map_add, map_smul, map_smul]
    rw [hlin]
    exact hK hx hy ha hb hab
  have hne : ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0).Nonempty := by
    obtain ⟨w, hw⟩ := hP
    exact ⟨WithLp.toLp 2 w, by simpa using hw⟩
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hconv
  rw [mem_intrinsicInterior] at hx
  obtain ⟨y0, hy0mem, rfl⟩ := hx
  rw [mem_interior_iff_mem_nhds] at hy0mem
  rw [Metric.mem_nhds_iff] at hy0mem
  obtain ⟨eps, heps, hball⟩ := hy0mem
  exact ⟨y0, eps, heps, hball⟩

/-- The flux polytope has positive intrinsic volume. -/
private theorem pos_hausdorff {m n D : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → ℝ)
    (hP : (fbaFeasible S l u 0).Nonempty) (hD : 1 ≤ D)
    (hdim : Module.finrank ℝ
      (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)).direction = D) :
    0 < μHE[D] ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) := by
  obtain ⟨y0, eps, heps, hball⟩ := exists_ball_subset_preimage S l u hP
  have hPnonempty : ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0).Nonempty := by
    obtain ⟨w, hw⟩ := hP
    exact ⟨WithLp.toLp 2 w, by simpa using hw⟩
  have _ : Nonempty (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
      Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)) := by
    obtain ⟨x, hx⟩ := hPnonempty
    exact ⟨⟨x, subset_affineSpan _ _ hx⟩⟩
  have hfinpos : 0 < Module.finrank ℝ (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)).direction := by
    rw [hdim]
    exact lt_of_lt_of_le zero_lt_one hD
  have _ : Nontrivial (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
      Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)).direction :=
    Module.nontrivial_of_finrank_pos hfinpos
  have hmp : MeasurePreserving (⇑(IsometryEquiv.vaddConst y0))
      (volume : Measure (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)).direction)
      (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0))) := by
    have h := EuclideanGeometry.measurePreserving_vaddConst (y0 :
      affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0))
    rw [hdim] at h
    exact h
  have hmeas_ball : MeasurableSet (Metric.ball y0 eps :
      Set (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0))) :=
    IsOpen.measurableSet Metric.isOpen_ball
  have hmap_eq := hmp.map_eq
  have hmeas_f : Measurable (⇑(IsometryEquiv.vaddConst y0) :
      (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)).direction →
      affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)) :=
    hmp.measurable
  have heq : (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)))
      (Metric.ball y0 eps) =
      volume ((IsometryEquiv.vaddConst y0) ⁻¹' (Metric.ball y0 eps)) := by
    have h1 : (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp :
        EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)))
        (Metric.ball y0 eps) =
        (Measure.map (⇑(IsometryEquiv.vaddConst y0))
          (volume : Measure (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
            Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)).direction))
        (Metric.ball y0 eps) := by
      rw [hmap_eq]
    rw [h1]
    rw [Measure.map_apply hmeas_f hmeas_ball]
  have hpre_ball : (IsometryEquiv.vaddConst y0) ⁻¹' (Metric.ball y0 eps) =
      Metric.ball ((IsometryEquiv.vaddConst y0).symm y0) eps := by
    exact IsometryEquiv.preimage_ball _ _ _
  have hvol_pos : 0 < volume ((IsometryEquiv.vaddConst y0) ⁻¹' (Metric.ball y0 eps) :
      Set (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)).direction) := by
    rw [hpre_ball]
    exact Metric.measure_ball_pos volume _ heps
  have hmu_ball_pos : 0 < (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)))
      (Metric.ball y0 eps) := by
    rw [heq]
    exact hvol_pos
  have hsub : ((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
      Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → EuclideanSpace ℝ (Fin n)) ''
      (Metric.ball y0 eps) ⊆
      (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0 := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hymem : y ∈ ((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → _) ⁻¹'
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0) :=
      hball hy
    simpa using hymem
  have hcoe_eq : (μHE[D] : Measure (EuclideanSpace ℝ (Fin n)))
      (((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → EuclideanSpace ℝ (Fin n)) ''
        (Metric.ball y0 eps)) =
      (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0))) (Metric.ball y0 eps) := by
    exact AffineSubspace.euclideanHausdorffMeasure_coe_image D _ _
  have hpos_image : 0 < (μHE[D] : Measure (EuclideanSpace ℝ (Fin n)))
      (((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → EuclideanSpace ℝ (Fin n)) ''
        (Metric.ball y0 eps)) := by
    rw [hcoe_eq]
    exact hmu_ball_pos
  exact lt_of_lt_of_le hpos_image (measure_mono hsub)

/-- The flux polytope in Euclidean space is compact. -/
private theorem isCompact_preimage_aux {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → ℝ) :
    IsCompact ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) := by
  have hK : IsCompact (fbaFeasible S l u 0) := by
    have hcl : IsClosed (fbaFeasible S l u 0) := by
      refine IsClosed.inter (isClosed_eq ?_ continuous_const)
        (IsClosed.inter (isClosed_le continuous_const continuous_id)
          (isClosed_le continuous_id continuous_const))
      exact Continuous.matrix_mulVec continuous_const continuous_id
    exact (isCompact_Icc (a := l) (b := u)).of_isClosed_subset hcl fun v hv => ⟨hv.2.1, hv.2.2⟩
  have hcont : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    have h := LinearMap.continuous_of_finiteDimensional
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
    simpa [WithLp.coe_symm_linearEquiv] using h
  have heq : (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0 =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ''
        fbaFeasible S l u 0 := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hv
      exact ⟨WithLp.ofLp v, hv, WithLp.toLp_ofLp 2 v⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
  rw [heq]
  exact hK.image hcont

/-- The flux polytope has finite intrinsic volume. -/
private theorem fin_hausdorff {m n D : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → ℝ)
    (hP : (fbaFeasible S l u 0).Nonempty)
    (hdim : Module.finrank ℝ
      (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)).direction = D) :
    μHE[D] ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) < ⊤ := by
  have hPnonempty : ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0).Nonempty := by
    obtain ⟨w, hw⟩ := hP
    exact ⟨WithLp.toLp 2 w, by simpa using hw⟩
  have hPcompact := isCompact_preimage_aux S l u
  have hPbounded : Bornology.IsBounded ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) :=
    hPcompact.isBounded
  obtain ⟨x0, hx0⟩ := hPnonempty
  obtain ⟨R, hPR⟩ := hPbounded.subset_ball x0
  have _ : Nonempty (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
      Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)) := ⟨⟨x0, subset_affineSpan _ _ hx0⟩⟩
  have hTsub : ((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
      Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → _) ⁻¹'
      ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0) ⊆
      Metric.ball (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0)) R := by
    intro y hy
    simp only [Set.mem_preimage] at hy
    simp only [Metric.mem_ball]
    have hmem : (y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball x0 R := hPR hy
    simp only [Metric.mem_ball] at hmem
    have hdist : dist y (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0)) = dist (y : EuclideanSpace ℝ (Fin n)) x0 := by
      rw [Subtype.dist_eq]
    rw [hdist]
    simpa using hmem
  have hmp : MeasurePreserving
      (⇑(IsometryEquiv.vaddConst (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0))))
      (volume : Measure (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)).direction)
      (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0))) := by
    have h := EuclideanGeometry.measurePreserving_vaddConst
      (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0))
    rw [hdim] at h
    exact h
  have hmeas_ball : MeasurableSet (Metric.ball
      (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0)) R) :=
    IsOpen.measurableSet Metric.isOpen_ball
  have hmap_eq := hmp.map_eq
  have hmeas_f : Measurable (⇑(IsometryEquiv.vaddConst
      (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0)))) :=
    hmp.measurable
  have heq : (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)))
      (Metric.ball (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0)) R) =
      volume ((IsometryEquiv.vaddConst (⟨x0, subset_affineSpan _ _ hx0⟩ :
        affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0))) ⁻¹'
        (Metric.ball (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0)) R)) := by
    have h1 : (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp :
        EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)))
        (Metric.ball (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0)) R) =
        (Measure.map (⇑(IsometryEquiv.vaddConst (⟨x0, subset_affineSpan _ _ hx0⟩ :
          affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0))))
          (volume : Measure (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
            Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)).direction))
        (Metric.ball (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0)) R) := by
      rw [hmap_eq]
    rw [h1]
    rw [Measure.map_apply hmeas_f hmeas_ball]
  have hpre_ball : (IsometryEquiv.vaddConst (⟨x0, subset_affineSpan _ _ hx0⟩ :
      affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0))) ⁻¹'
        (Metric.ball (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0)) R) =
      Metric.ball ((IsometryEquiv.vaddConst (⟨x0, subset_affineSpan _ _ hx0⟩ :
        affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0))).symm
        (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0))) R := by
    exact IsometryEquiv.preimage_ball _ _ _
  have hvol_lt : volume ((IsometryEquiv.vaddConst (⟨x0, subset_affineSpan _ _ hx0⟩ :
      affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0))) ⁻¹'
        (Metric.ball (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0)) R) :
      Set (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)).direction) < ⊤ := by
    rw [hpre_ball]
    exact measure_ball_lt_top
  have hmu_ball_lt : (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)))
      (Metric.ball (⟨x0, subset_affineSpan _ _ hx0⟩ : affineSpan ℝ
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0)) R) < ⊤ := by
    rw [heq]
    exact hvol_lt
  have hmu_T_lt : (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)))
      (((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → _) ⁻¹'
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0)) < ⊤ := by
    exact lt_of_le_of_lt (measure_mono hTsub) hmu_ball_lt
  have hPeq : (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0 =
      ((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → EuclideanSpace ℝ (Fin n)) ''
        (((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → _) ⁻¹'
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0)) := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨z, subset_affineSpan _ _ hz⟩, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hcoe_img : (μHE[D] : Measure (EuclideanSpace ℝ (Fin n)))
      (((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → EuclideanSpace ℝ (Fin n)) ''
        (((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → _) ⁻¹'
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0))) =
      (μHE[D] : Measure (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)))
        (((↑) : affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0) → _) ⁻¹'
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0)) :=
    AffineSubspace.euclideanHausdorffMeasure_coe_image D _ _
  rw [hPeq, hcoe_img]
  exact hmu_T_lt

/-- The flux polytope is measurable. -/
private theorem measurableSet_preimage_aux {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → ℝ) :
    MeasurableSet ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) :=
  (isCompact_preimage_aux S l u).isClosed.measurableSet

/-- The growth rate is continuous. -/
private theorem continuous_growth_aux {n : ℕ} (ξ : Fin n → ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) => ∑ i, ξ i * v i) := by
  apply continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.mul (PiLp.continuous_apply 2 _ i)

/-- Continuous functions on the polytope are integrable. -/
private theorem integrableOn_of_continuousOn_aux {n : ℕ} {D : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → ℝ)
    (hfin : μHE[D] ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) < ⊤)
    (hf : ContinuousOn f ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0)) :
    IntegrableOn f ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) μHE[D] :=
  hf.integrableOn_of_subset_isCompact (isCompact_preimage_aux S l u)
    (measurableSet_preimage_aux S l u) le_rfl (ne_of_lt hfin)

/-- On a nonempty, bounded steady-state flux polytope of affine dimension `D ≥ 1`,
the Boltzmann density is proportional to `exp (β * growth v)` for `β ≥ 0`.
Its mean growth and differential entropy are the corresponding integrals, and its
information cost is the entropy deficit relative to the uniform density at `β = 0`.
Entropy and information cost use base-two logarithms and are measured in bits.

Fluxes carry the Euclidean metric. The normalized Euclidean Hausdorff measure
`μHE[D]` gives intrinsic `D`-dimensional volume, including for polytopes of lower
dimension than the ambient flux space. Positive finite volume, a positive partition
function, and integrability express the probability and finite-entropy semantics.
The stoichiometric matrix has metabolite rows and reaction columns.

Source: D. De Martino, A. M. C. Andersson, T. Bergmiller, C. C. Guet and G. Tkačik,
"Statistical mechanics for metabolic networks during steady state growth",
Nature Communications 9 (2018), 2988, Methods, Eqs. (5)–(10),
https://doi.org/10.1038/s41467-018-05417-9. -/
public theorem exists_boltzmannFluxDistribution {m n D : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (l u ξ : Fin n → ℝ)
    (hlu : l ≤ u) (hP : (fbaFeasible S l u 0).Nonempty) (hD : 1 ≤ D)
    (hdim : Module.finrank ℝ
      (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)).direction = D) :
    let P : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' fbaFeasible S l u 0
    let μ : Measure (EuclideanSpace ℝ (Fin n)) := μHE[D]
    let growth : EuclideanSpace ℝ (Fin n) → ℝ := fun v => ∑ i, ξ i * v i
    0 < μ P ∧ μ P < ⊤ ∧
      ∃ (Z : ℝ → ℝ) (density : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
        (meanGrowth entropy informationCost : ℝ → ℝ),
        (∀ v ∈ P, density 0 v = 1 / (μ P).toReal) ∧
        ∀ β : ℝ, 0 ≤ β →
          Z β = (∫ v in P, Real.exp (β * growth v) ∂μ) ∧
          IntegrableOn (fun v => Real.exp (β * growth v)) P μ ∧
          0 < Z β ∧
          (∀ v ∈ P, density β v = Real.exp (β * growth v) / Z β) ∧
          (∀ v ∈ P, 0 < density β v) ∧
          IntegrableOn (density β) P μ ∧
          (∫ v in P, density β v ∂μ) = 1 ∧
          IntegrableOn (fun v => growth v * density β v) P μ ∧
          meanGrowth β = (∫ v in P, growth v * density β v ∂μ) ∧
          IntegrableOn (fun v => density β v * Real.logb 2 (density β v)) P μ ∧
          entropy β = -(∫ v in P, density β v * Real.logb 2 (density β v) ∂μ) ∧
          informationCost β = entropy 0 - entropy β := by
  have _ : l ≤ u := hlu
  have hpos : 0 < μHE[D] ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) :=
    pos_hausdorff S l u hP hD hdim
  have hfin : μHE[D] ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
      fbaFeasible S l u 0) < ⊤ :=
    fin_hausdorff S l u hP hdim
  set Z0 : ℝ → ℝ := fun β => ∫ v in (WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0,
      Real.exp (β * (∑ i, ξ i * v i)) ∂μHE[D] with hZ0
  set d0 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun β v =>
    Real.exp (β * (∑ i, ξ i * v i)) / Z0 β with hd0
  set mg0 : ℝ → ℝ := fun β => ∫ v in (WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0,
      (∑ i, ξ i * v i) * d0 β v ∂μHE[D] with hmg0
  set e0 : ℝ → ℝ := fun β => -(∫ v in (WithLp.ofLp :
      EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' fbaFeasible S l u 0,
      d0 β v * Real.logb 2 (d0 β v) ∂μHE[D]) with he0
  set ic0 : ℝ → ℝ := fun β => e0 0 - e0 β with hic0
  refine ⟨?_, ?_, Z0, d0, mg0, e0, ic0, ?_, ?_⟩
  · exact hpos
  · exact hfin
  · intro v hv
    have hexp : Real.exp ((0 : ℝ) * (∑ i, ξ i * v i)) = 1 := by
      rw [zero_mul, Real.exp_zero]
    have hZ0 : Z0 0 = (μHE[D] ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
        Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)).toReal := by
      have hfun : (fun v : EuclideanSpace ℝ (Fin n) =>
          Real.exp ((0 : ℝ) * (∑ i, ξ i * v i))) = (fun _ => 1) := by
        funext w
        rw [zero_mul, Real.exp_zero]
      have h1 : Z0 0 = ∫ _ in (WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0, (1 : ℝ) ∂μHE[D] := by
        simp only [hZ0]
        rw [hfun]
      rw [h1]
      rw [setIntegral_const]
      simp only [smul_eq_mul, mul_one]
      rfl
    simp only [hd0]
    rw [hexp, hZ0]
  · intro β hβ
    have hcont_exp : Continuous (fun v : EuclideanSpace ℝ (Fin n) =>
        Real.exp (β * (∑ i, ξ i * v i))) := by
      apply Real.continuous_exp.comp _
      apply Continuous.mul continuous_const (continuous_growth_aux ξ)
    have hint_exp : IntegrableOn (fun v : EuclideanSpace ℝ (Fin n) =>
        Real.exp (β * (∑ i, ξ i * v i)))
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0) μHE[D] :=
      integrableOn_of_continuousOn_aux S l u hfin hcont_exp.continuousOn
    have hZpos : 0 < Z0 β := by
      have hf : 0 ≤ᵐ[μHE[D].restrict ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0)]
          (fun v : EuclideanSpace ℝ (Fin n) => Real.exp (β * (∑ i, ξ i * v i))) :=
        Filter.Eventually.of_forall fun v => (Real.exp_pos _).le
      have hsupp : Function.support (fun v : EuclideanSpace ℝ (Fin n) =>
          Real.exp (β * (∑ i, ξ i * v i))) ∩
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0) =
          (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0 := by
        have hsub : ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0) ⊆
            Function.support (fun v : EuclideanSpace ℝ (Fin n) =>
              Real.exp (β * (∑ i, ξ i * v i))) := by
          intro v hv
          simp only [Function.mem_support]
          exact Real.exp_ne_zero _
        exact Set.inter_eq_self_of_subset_right hsub
      have hpos_int : 0 < ∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0,
          Real.exp (β * (∑ i, ξ i * v i)) ∂μHE[D] := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae hf hint_exp]
        rw [hsupp]
        exact hpos
      have hZeq : Z0 β = ∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0,
          Real.exp (β * (∑ i, ξ i * v i)) ∂μHE[D] := rfl
      rw [hZeq]
      exact hpos_int
    have hcont_dens : Continuous (d0 β) := by
      have hexp : Continuous (fun v : EuclideanSpace ℝ (Fin n) =>
          Real.exp (β * (∑ i, ξ i * v i))) := hcont_exp
      have heq : d0 β = fun v : EuclideanSpace ℝ (Fin n) =>
          Real.exp (β * (∑ i, ξ i * v i)) / Z0 β := rfl
      rw [heq]
      exact hexp.div_const _
    have hint_dens : IntegrableOn (d0 β)
        ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0) μHE[D] :=
      integrableOn_of_continuousOn_aux S l u hfin hcont_dens.continuousOn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · exact hint_exp
    · exact hZpos
    · intro v hv
      rfl
    · intro v hv
      have hexp_pos : 0 < Real.exp (β * (∑ i, ξ i * v i)) := Real.exp_pos _
      have hZne : 0 < Z0 β := hZpos
      have heq : d0 β v = Real.exp (β * (∑ i, ξ i * v i)) / Z0 β := rfl
      rw [heq]
      exact div_pos hexp_pos hZne
    · exact hint_dens
    · have hZne : Z0 β ≠ 0 := ne_of_gt hZpos
      have hfun_eq : (d0 β) = (Z0 β)⁻¹ • (fun v : EuclideanSpace ℝ (Fin n) =>
          Real.exp (β * (∑ i, ξ i * v i))) := by
        funext v
        simp only [hd0, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      have hZeq : Z0 β = ∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0,
          Real.exp (β * (∑ i, ξ i * v i)) ∂μHE[D] := rfl
      calc (∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
          fbaFeasible S l u 0, d0 β v ∂μHE[D])
          = ∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0, ((Z0 β)⁻¹ • (fun w : EuclideanSpace ℝ (Fin n) =>
              Real.exp (β * (∑ i, ξ i * w i)))) v ∂μHE[D] := by
            rw [hfun_eq]
        _ = (Z0 β)⁻¹ • ∫ v in (WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
            Fin n → ℝ) ⁻¹' fbaFeasible S l u 0,
            Real.exp (β * (∑ i, ξ i * v i)) ∂μHE[D] := by
            simp only [Pi.smul_apply]
            rw [integral_smul]
        _ = (Z0 β)⁻¹ • Z0 β := by
            rw [← hZeq]
        _ = 1 := by
            simp [smul_eq_mul, inv_mul_cancel₀ hZne]
    · have hcont_mul : Continuous (fun v : EuclideanSpace ℝ (Fin n) =>
          (∑ i, ξ i * v i) * d0 β v) :=
        (continuous_growth_aux ξ).mul hcont_dens
      exact integrableOn_of_continuousOn_aux S l u hfin hcont_mul.continuousOn
    · rfl
    · have hpos_dens : ∀ v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0, 0 < d0 β v := by
        intro v hv
        have hexp_pos : 0 < Real.exp (β * (∑ i, ξ i * v i)) := Real.exp_pos _
        have heq : d0 β v = Real.exp (β * (∑ i, ξ i * v i)) / Z0 β := rfl
        rw [heq]
        exact div_pos hexp_pos hZpos
      have hne : ∀ v ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin n) →
          Fin n → ℝ) ⁻¹' fbaFeasible S l u 0, d0 β v ≠ 0 := by
        intro v hv
        exact ne_of_gt (hpos_dens v hv)
      have hcont_log : ContinuousOn (fun v : EuclideanSpace ℝ (Fin n) =>
          Real.logb 2 (d0 β v))
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0) :=
        ContinuousOn.logb hcont_dens.continuousOn hne
      have hcont_mul_log : ContinuousOn (fun v : EuclideanSpace ℝ (Fin n) =>
          d0 β v * Real.logb 2 (d0 β v))
          ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
            fbaFeasible S l u 0) :=
        hcont_dens.continuousOn.mul hcont_log
      exact integrableOn_of_continuousOn_aux S l u hfin hcont_mul_log
    · rfl
    · rfl

end Domains.Biology.BoltzmannFluxDistribution
