/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

-- `Manifold.IsSubmersionOfComplement` is not `@[expose]` at this Mathlib pin, and
-- `Bundle.isSubmersionOfComplement_proj` must unfold it.
import all Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The projection of a vector bundle is a submersion

Let `V → B` be a fiber bundle over a manifold `B` with model `IB : ModelWithCorners 𝕜 EB HB`,
whose model fiber `F` is a normed space over a nontrivially normed field `𝕜`. The extended chart
of the total space at a point `z` has values in `EB × F`, and its first coordinate is obtained by
applying the extended chart of `B` at `π z` to the base point. So, read in these extended charts,
the projection is the first projection `(u, v) ↦ u` of `EB × F` (`Bundle.writtenInExtChartAt_proj`).

* Differentiating this identity, the tangent map of the projection at any point is
  `ContinuousLinearMap.fst 𝕜 EB F` (`Bundle.mfderiv_proj`), and it is onto
  (`Bundle.surjective_mfderiv_proj`).
* For a `C^n` vector bundle over a `C^n` manifold, the same identity, for the charts at `z` and
  at `π z` (which belong to the maximal atlases), exhibits the projection at `z` as a `C^n`
  submersion with the explicit complement `F` (`Bundle.isSubmersionAtOfComplement_proj`,
  `Bundle.isSubmersionOfComplement_proj`), hence as a `C^n` submersion
  (`Bundle.isSubmersion_proj`). This proof does not use the surjectivity of the tangent map.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Exercise 10.1.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle

open scoped Manifold Topology ContDiff

namespace Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] {n : ℕ∞ω}

/-- Read through the extended chart of the total space at `z` and the extended chart of the base
at `π z`, the projection of a fiber bundle sends each point `y` of the target of the first chart
(a subset of `EB × F`) to its first coordinate `y.1`. -/
theorem writtenInExtChartAt_proj (z : TotalSpace F V) {y : EB × F}
    (hy : y ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) z).target) :
    writtenInExtChartAt (IB.prod 𝓘(𝕜, F)) IB z (π F V) y = y.1 := by
  have hy1 : y.1 ∈ (extChartAt IB z.proj).target := by
    rw [FiberBundle.extChartAt, PartialEquiv.trans_target] at hy
    exact hy.1.1
  have hy2 : ((extChartAt IB z.proj).symm y.1, y.2) ∈ (trivializationAt F V z.proj).target := by
    rw [FiberBundle.extChartAt, PartialEquiv.trans_target, PartialEquiv.prod_target] at hy
    exact hy.2
  change (extChartAt IB z.proj) ((extChartAt (IB.prod 𝓘(𝕜, F)) z).symm y).proj = y.1
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.coe_trans_symm, PartialEquiv.prod_coe_symm, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_apply, Function.id_def]
  trans (extChartAt IB z.proj) ((extChartAt IB z.proj).symm y.1)
  · congr 1
    exact (trivializationAt F V z.proj).proj_symm_apply hy2
  · exact (extChartAt IB z.proj).right_inv hy1

/-- At each point `z` of the total space of a fiber bundle, the projection has derivative
`ContinuousLinearMap.fst 𝕜 EB F` in the sense of `HasMFDerivAt`. -/
theorem hasMFDerivAt_proj (z : TotalSpace F V) :
    HasMFDerivAt (IB.prod 𝓘(𝕜, F)) IB (π F V) z (ContinuousLinearMap.fst 𝕜 EB F) := by
  refine ⟨(FiberBundle.continuous_proj F V).continuousAt, ?_⟩
  have hz : (extChartAt (IB.prod 𝓘(𝕜, F)) z) z ∈ (extChartAt (IB.prod 𝓘(𝕜, F)) z).target :=
    mem_extChartAt_target z
  refine (ContinuousLinearMap.fst 𝕜 EB F).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
    ?_ (writtenInExtChartAt_proj z hz)
  filter_upwards [extChartAt_target_mem_nhdsWithin z] with y hy
  exact writtenInExtChartAt_proj z hy

/-- At each point `z` of the total space of a fiber bundle, the tangent map of the projection is
`ContinuousLinearMap.fst 𝕜 EB F`, which forgets the fiber coordinate. -/
@[simp]
theorem mfderiv_proj (z : TotalSpace F V) :
    mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) z = ContinuousLinearMap.fst 𝕜 EB F :=
  HasMFDerivAt.mfderiv (hasMFDerivAt_proj z)

/-- At each point of the total space of a fiber bundle, the tangent map of the projection is
onto. -/
theorem surjective_mfderiv_proj (z : TotalSpace F V) :
    Function.Surjective (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F V) z) := by
  rw [mfderiv_proj]
  exact fun w ↦ ⟨(w, 0), rfl⟩

variable [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle n F V IB] [IsManifold IB n B]

/-- Let `V` be a `C^n` vector bundle with model fiber `F` over a `C^n` manifold `B`. Then at each
point `z` of the total space the projection is a `C^n` submersion with complement `F` (witnessed
by the charts at `z` and `π z`, in whose extended charts it is the first projection
`(u, v) ↦ u` of `EB × F`). -/
theorem isSubmersionAtOfComplement_proj (z : TotalSpace F V) :
    Manifold.IsSubmersionAtOfComplement F (IB.prod 𝓘(𝕜, F)) IB n (π F V) z := by
  refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt
    (FiberBundle.continuous_proj F V).continuousAt (ContinuousLinearEquiv.refl 𝕜 (EB × F))
    (chartAt (ModelProd HB F) z) (chartAt HB z.proj) (mem_chart_source (ModelProd HB F) z)
    (mem_chart_source HB z.proj) (IsManifold.chart_mem_maximalAtlas (I := IB.prod 𝓘(𝕜, F)) z)
    (IsManifold.chart_mem_maximalAtlas (I := IB) z.proj) fun y hy ↦ ?_
  exact writtenInExtChartAt_proj z hy

/-- Let `V` be a `C^n` vector bundle with model fiber `F` over a `C^n` manifold `B`. Then the
projection is a `C^n` submersion with complement `F` at each point of the total space. -/
theorem isSubmersionOfComplement_proj :
    Manifold.IsSubmersionOfComplement F (IB.prod 𝓘(𝕜, F)) IB n (π F V) :=
  fun z ↦ isSubmersionAtOfComplement_proj z

/-- For a `C^n` vector bundle over a `C^n` manifold, the projection is a `C^n` submersion. -/
theorem isSubmersion_proj : Manifold.IsSubmersion (IB.prod 𝓘(𝕜, F)) IB n (π F V) :=
  isSubmersionOfComplement_proj.isSubmersion

end Bundle
