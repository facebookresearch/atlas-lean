/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import MathlibExt.Geometry.Manifold.RiemannianMetricExistence
import MathlibExt.Geometry.Manifold.LocalDiffeomorphOfBijectiveMFDeriv
import MathlibExt.Geometry.Manifold.VectorBundle.ProjSubmersion

/-!
# Legendre transforms and hyperregular Lagrangians

The fiber derivative exchanges velocities for covectors. In the hyperregular case its inverse
recovers the velocity from the derivative of the Hamiltonian along the momentum fiber.

## References

* [R. Abraham and J. E. Marsden, *Foundations of Mechanics*][abraham1978foundations].
* [V. I. Arnold, *Mathematical Methods of Classical Mechanics*][arnold1989mechanics].
-/

open Bundle
open scoped Manifold ContDiff

namespace WantedExt.Physics

/-- A differential form expressed in an extended chart of a manifold without boundary. -/
@[expose] public noncomputable def legendreFormInChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (x : M) (y : E) : ContinuousAlternatingMap ℝ E ℝ (Fin k) :=
  let e := (chartAt H x).transHomeomorph I.toHomeomorph
  (α (e.symm y)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ, E) I e.symm y).comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)

/-- Smoothness of a differential form in the charts of a manifold without boundary. -/
@[expose] public def legendreSmoothForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k)) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (legendreFormInChart I α x) (extChartAt I x).target

/-- Exterior differentiation on a manifold without boundary, transported from a chart back to
its tangent space. The boundaryless model gives open chart targets for ambient differentiation. -/
@[expose] public noncomputable def legendreExteriorDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (x : M) : ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin (k + 1)) :=
  (extDeriv (legendreFormInChart I α x) (extChartAt I x x)).compContinuousLinearMap
    ((NormedSpace.fromTangentSpace (extChartAt I x x)).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x))

/-- A smooth, closed, nondegenerate two-form on a manifold without boundary. -/
public def legendreSymplecticForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (form : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2)) : Prop :=
  legendreSmoothForm I form ∧ (∀ x, legendreExteriorDerivative I form x = 0) ∧
    ∀ (x : M) (u : TangentSpace I x), (∀ v, form x ![u, v] = 0) → u = 0

open Set Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

local notation "IQ" => 𝓘(ℝ, E)
local notation "IT" => ModelWithCorners.prod IQ 𝓘(ℝ, E)
local notation "IC" => ModelWithCorners.prod IQ 𝓘(ℝ, E →L[ℝ] ℝ)
local notation "TQ" => TangentBundle IQ Q
local notation "CQ" => TotalSpace (E →L[ℝ] ℝ) (fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q)
local notation "TV" => TangentSpace IQ (M := Q)

private def fiberMap (L : TQ → ℝ) (v : TQ) : CQ :=
  ⟨v.1, fderiv ℝ (fun w : TV v.1 => L ⟨v.1, w⟩) v.2⟩

private theorem smoothFiberInclusion (q : Q) :
    ContMDiff IQ IT ∞ (fun v : E => (⟨q, v⟩ : TQ)) := by
  intro v
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_const, ?_⟩
  let e := trivializationAt E TV q
  have hq := mem_baseSet_trivializationAt E TV q
  let A : E →L[ℝ] E := e.continuousLinearMapAt ℝ q
  exact A.contDiff.contMDiff.contMDiffAt.congr_of_eventuallyEq <|
    Eventually.of_forall fun w => (e.continuousLinearMapAt_apply_of_mem ℝ hq w).symm

private theorem fiberLineDeriv (L : TQ → ℝ) (hL : ContMDiff IT 𝓘(ℝ, ℝ) ∞ L)
    (q : Q) (v w : E) : HasDerivAt (fun s : ℝ => L ⟨q, v + s • w⟩)
      ((fiberMap L ⟨q, v⟩).2 w) 0 := by
  let l : E → ℝ := fun w => L ⟨q, w⟩
  change HasDerivAt (fun s : ℝ => l (v + s • w)) (fderiv ℝ l v w) 0
  have h : Differentiable ℝ l :=
    (hL.comp (smoothFiberInclusion q)).contDiff.differentiable (by simp)
  have hl : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v)
  simpa [Function.comp_def] using! (h (v + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 hl

private theorem inverseFiberChart (v : TQ) (b : E)
    (hb : (extChartAt IQ v.1).symm b ∈ (trivializationAt E TV v.1).baseSet) (w : E) :
    (extChartAt IT v).symm (b, w) = ⟨(extChartAt IQ v.1).symm b,
      (trivializationAt E TV v.1).symmL ℝ ((extChartAt IQ v.1).symm b) w⟩ := by
  rw [FiberBundle.extChartAt]
  let e := trivializationAt E TV v.1
  let q := (extChartAt IQ v.1).symm b
  change e.toPartialEquiv.symm (q, w) = ⟨q, e.symmL ℝ q w⟩
  rw [e.symmL_apply hb, e.mk_symm hb]
  rfl

private theorem cotangentChart (p r : CQ) :
    extChartAt IC p r =
      (extChartAt IQ p.1 r.1, r.2.comp ((trivializationAt E TV p.1).symmL ℝ r.1)) := by
  change chartAt (ModelProd E (E →L[ℝ] ℝ)) p r = _
  rw [chartAt_hom]
  congr 1
  unfold ContinuousLinearMap.inCoordinates
  change ((Trivial.trivialization Q ℝ).continuousLinearMapAt ℝ r.1).comp _ = _
  rw [Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]

private theorem fiberMapChart (L : TQ → ℝ) (hL : ContMDiff IT 𝓘(ℝ, ℝ) ∞ L)
    (v : TQ) (y : E × E) (hy : y ∈ (extChartAt IT v).target) :
    extChartAt IC (fiberMap L v) (fiberMap L ((extChartAt IT v).symm y)) =
      (y.1, fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2) := by
  rw [FiberBundle.extChartAt_target] at hy
  let q := (extChartAt IQ v.1).symm y.1
  let A : E →L[ℝ] E := (trivializationAt E TV v.1).symmL ℝ q
  let l : E → ℝ := fun w => L ⟨q, w⟩
  have hc (w : E) : (extChartAt IT v).symm (y.1, w) = (⟨q, A w⟩ : TQ) :=
    inverseFiberChart v y.1 hy.1.2 w
  rw [cotangentChart, ← Prod.eta y, hc]
  simp_rw [hc]
  refine Prod.ext ((extChartAt IQ v.1).right_inv hy.1.1) ?_
  have hl : Differentiable ℝ l :=
    (hL.comp (smoothFiberInclusion q)).contDiff.differentiable (by simp)
  change (fderiv ℝ l (A y.2)).comp A = fderiv ℝ (l ∘ A) y.2
  exact ((hl _).hasFDerivAt.comp y.2 A.hasFDerivAt).fderiv.symm

private theorem smoothFiberMap (L : TQ → ℝ) (hL : ContMDiff IT 𝓘(ℝ, ℝ) ∞ L) :
    ContMDiff IT IC ∞ (fiberMap L) := by
  intro v
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_proj TV, ?_⟩
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  let e := extChartAt IT v
  let a := e v
  let l : E × E → ℝ := L ∘ e.symm
  have hl : ContDiffAt ℝ ∞ l a :=
    (hL.contMDiffAt.comp a ((contMDiffOn_extChartAt_symm v).contMDiffAt
      ((isOpen_extChartAt_target v).mem_nhds (mem_extChartAt_target v)))).contDiffAt
  have hp : ContDiffAt ℝ ∞ (fun y : E × E => fderiv ℝ (fun w => l (y.1, w)) y.2) a :=
    ContDiffAt.fderiv (f := fun (y : E × E) w => l (y.1, w)) (g := Prod.snd)
      (hl.comp (a, a.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_target v).mem_nhds (mem_extChartAt_target (I := IT) v)]
    with y hy
  exact congrArg Prod.snd (fiberMapChart L hL v y hy)

private theorem smoothEnergy (L : TQ → ℝ) (hL : ContMDiff IT 𝓘(ℝ, ℝ) ∞ L) :
    ContMDiff IT 𝓘(ℝ, ℝ) ∞ (fun v : TQ => (fiberMap L v).2 v.2 - L v) := by
  have hp := (smoothFiberMap L hL).clm_bundle_apply (v := fun v : TQ => v.2) contMDiff_id
  intro v
  have hv := (contMDiffAt_totalSpace_iff.mp (hp v)).2
  exact (contDiff_fst.sub contDiff_snd).comp_contMDiffAt (hv.prodMk_space (hL v))

private theorem tangentTrivCenter (q : Q) (w : E) :
    (trivializationAt E TV q (⟨q, w⟩ : TQ)).2 = w := by
  have he := (trivializationAt E TV q).continuousLinearMapAt_apply_of_mem ℝ
    (mem_baseSet_trivializationAt E TV q) (show TV q from w)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source E q),
    mfderiv_extChartAt_self] at he
  exact he.symm

private theorem cotangentTrivCenter (q : Q) (p : E →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] ℝ) (fun q : Q => TV q →L[ℝ] Trivial Q ℝ q) q
      (⟨q, p⟩ : CQ)).2 = p := by
  rw [hom_trivializationAt_apply]
  change ContinuousLinearMap.inCoordinates E TV ℝ (Trivial Q ℝ) q q q q p = p
  unfold ContinuousLinearMap.inCoordinates
  change ((Trivial.trivialization Q ℝ).continuousLinearMapAt ℝ q).comp _ = _
  rw [Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    TangentBundle.symmL_trivializationAt (mem_chart_source E q),
    mfderivWithin_range_extChartAt_symm]
  rfl

private theorem smoothCotangentInclusion (q : Q) :
    ContMDiff 𝓘(ℝ, E →L[ℝ] ℝ) IC ∞ (fun p : E →L[ℝ] ℝ => (⟨q, p⟩ : CQ)) := by
  intro p
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_const, ?_⟩
  exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall (cotangentTrivCenter q))

private theorem inverseFiber (L : TQ → ℝ) (d : Diffeomorph IT IC TQ CQ ∞)
    (hd : ⇑d = fiberMap L) (p : CQ) : (d.symm p).1 = p.1 := by
  have h := d.apply_symm_apply p
  change (d : TQ → CQ) (d.symm p) = p at h
  rw [hd] at h
  exact congrArg TotalSpace.proj h

private theorem inverseFiberSmooth (L : TQ → ℝ) (d : Diffeomorph IT IC TQ CQ ∞)
    (hd : ⇑d = fiberMap L) (q : Q) :
    ContDiff ℝ ∞ (fun p : E →L[ℝ] ℝ => (d.symm (⟨q, p⟩ : CQ)).2 : (E →L[ℝ] ℝ) → E) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hv := (contMDiffAt_totalSpace_iff.mp
    ((d.symm.contMDiff.comp (smoothCotangentInclusion q)) p)).2
  apply ContMDiffAt.contDiffAt
  refine hv.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  change (d.symm (⟨q, r⟩ : CQ)).2 = (trivializationAt E TV (d.symm (⟨q, p⟩ : CQ)).1
    (d.symm (⟨q, r⟩ : CQ))).2
  rw [inverseFiber L d hd (⟨q, p⟩ : CQ)]
  let z : TQ := d.symm (⟨q, r⟩ : CQ)
  have hz : z.1 = q := inverseFiber L d hd _
  change z.2 = (trivializationAt E TV q z).2
  rw [← hz]
  exact (tangentTrivCenter (E := E) z.1 z.2).symm

-- Along a fixed fiber, the two terms involving the derivative of the inverse velocity cancel.
private theorem inverseFiberDeriv (L : TQ → ℝ) (hL : ContMDiff IT 𝓘(ℝ, ℝ) ∞ L)
    (d : Diffeomorph IT IC TQ CQ ∞) (hd : ⇑d = fiberMap L) (q : Q) (p δ : E →L[ℝ] ℝ) :
    let H := (fun v : TQ => (fiberMap L v).2 v.2 - L v) ∘ d.symm
    HasDerivAt (fun s : ℝ => H ⟨q, p + s • δ⟩) (δ (d.symm (⟨q, p⟩ : CQ)).2) 0 := by
  intro H
  let V : (E →L[ℝ] ℝ) → E := fun r => (d.symm (⟨q, r⟩ : CQ)).2
  let l : E → ℝ := fun w => L ⟨q, w⟩
  let c : ℝ → (E →L[ℝ] ℝ) := fun s => p + s • δ
  have hd' (r : E →L[ℝ] ℝ) : fiberMap L (d.symm (⟨q, r⟩ : CQ)) = ⟨q, r⟩ := by
    rw [← hd]; exact d.apply_symm_apply _
  have hz (r : E →L[ℝ] ℝ) : (⟨q, V r⟩ : TQ) = d.symm (⟨q, r⟩ : CQ) := by
    let z := d.symm (⟨q, r⟩ : CQ)
    have hq : z.1 = q := inverseFiber L d hd _
    change (⟨q, (z.2 : E)⟩ : TQ) = z
    rw [← hq]
  have hmom : fderiv ℝ l (V p) = p := by
    have h := hd' p
    rw [← hz p] at h
    let snd : CQ → (E →L[ℝ] ℝ) := fun z => z.2
    exact congrArg snd h
  have hH (r : E →L[ℝ] ℝ) : H ⟨q, r⟩ = r (V r) - l (V r) := by
    change (fiberMap L (d.symm (⟨q, r⟩ : CQ))).2 (V r) - L (d.symm (⟨q, r⟩ : CQ)) = _
    rw [hd' r, ← hz r]
    rfl
  have hc : HasDerivAt c δ 0 := by
    simpa [c] using (((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add p)
  have hc0 : c 0 = p := by simp [c]
  have hV : Differentiable ℝ V := (inverseFiberSmooth L d hd q).differentiable (by simp)
  have hl : Differentiable ℝ l :=
    (hL.comp (smoothFiberInclusion q)).contDiff.differentiable (by simp)
  have hv := (hV (c 0)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hp := (hc.clm_apply hv).sub ((hl _).hasFDerivAt.comp_hasDerivAt 0 hv)
  change HasDerivAt (fun s => H ⟨q, c s⟩) (δ (V p)) 0
  simp_rw [hH]
  simpa [Function.comp_def, hc0, hmom] using! hp

private theorem mfderivVelocityInclusion (q : Q) (v : E) :
    HasMFDerivAt IQ IT (fun w : E => (⟨q, w⟩ : TQ)) v (ContinuousLinearMap.inr ℝ E E) := by
  refine ⟨(smoothFiberInclusion q).continuous.continuousAt, ?_⟩
  have h (w : E) : extChartAt IT (⟨q, v⟩ : TQ) ⟨q, w⟩ = (extChartAt IQ q q, w) := by
    rw [FiberBundle.extChartAt]
    exact Prod.ext (congrArg (extChartAt IQ q)
      ((trivializationAt E TV q).coe_fst' (x := (⟨q, w⟩ : TQ))
        (mem_baseSet_trivializationAt E TV q)))
      (tangentTrivCenter q w)
  exact (hasFDerivAt_prodMk_right (𝕜 := ℝ) (extChartAt IQ q q) v).hasFDerivWithinAt.congr
    (fun w _ => h w) (h v)

private theorem mfderivMomentumInclusion (q : Q) (v : E →L[ℝ] ℝ) :
    HasMFDerivAt 𝓘(ℝ, E →L[ℝ] ℝ) IC (fun w : E →L[ℝ] ℝ => (⟨q, w⟩ : CQ)) v
      (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ)) := by
  refine ⟨(smoothCotangentInclusion q).continuous.continuousAt, ?_⟩
  have h (w : E →L[ℝ] ℝ) : extChartAt IC (⟨q, v⟩ : CQ) ⟨q, w⟩ = (extChartAt IQ q q, w) := by
    change chartAt (ModelProd E (E →L[ℝ] ℝ)) (⟨q, v⟩ : CQ) ⟨q, w⟩ = _
    rw [chartAt_hom]
    exact Prod.ext rfl (cotangentTrivCenter q w)
  exact (hasFDerivAt_prodMk_right (𝕜 := ℝ) (extChartAt IQ q q) v).hasFDerivWithinAt.congr
    (fun w _ => h w) (h v)

private theorem blockBijective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : (E × V) →L[ℝ] E × W) (B : V →L[ℝ] W)
    (hbase : ∀ t, (A t).1 = t.1) (hvert : ∀ v, A (0, v) = (0, B v)) :
    Function.Bijective A ↔ Function.Bijective B := by
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · intro x y h
      have : ((0 : E), x) = (0, y) := hi (a₁ := (0, x)) (a₂ := (0, y)) (by simp only [hvert, h])
      exact congrArg Prod.snd this
    · intro w
      obtain ⟨⟨x, v⟩, h⟩ := hs (0, w)
      have : x = 0 := (hbase _).symm.trans (congrArg Prod.fst h)
      subst x
      exact ⟨v, congrArg Prod.snd ((hvert v).symm.trans h)⟩
  · rintro ⟨hi, hs⟩
    constructor
    · apply (injective_iff_map_eq_zero _).2
      rintro ⟨x, v⟩ h
      have : x = 0 := (hbase _).symm.trans (congrArg Prod.fst h)
      subst x
      rw [hvert] at h
      exact Prod.ext rfl (hi ((congrArg Prod.snd h).trans B.map_zero.symm))
    · rintro ⟨x, w⟩
      obtain ⟨v, hv⟩ := hs (w - (A (x, 0)).2)
      refine ⟨(x, 0) + (0, v), ?_⟩
      rw [map_add, hvert, hv]
      apply Prod.ext <;> simp [hbase]

-- The derivative preserves the base coordinate; its vertical block is the fiber Hessian.
private theorem regularIff (L : TQ → ℝ) (hL : ContMDiff IT 𝓘(ℝ, ℝ) ∞ L)
    (hpos : 0 < Module.finrank ℝ E) :
    IsLocalDiffeomorph IT IC ∞ (fiberMap L) ↔ ∀ (q : Q) (v : E),
      Function.Bijective (fderiv ℝ (fun u : E => fderiv ℝ (fun w : E => L ⟨q, w⟩) u) v) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos hpos
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hf := smoothFiberMap L hL
  rw [isLocalDiffeomorph_iff_bijective_mfderiv (by simp) hf]
  have h (q : Q) (v : E) := (hf (⟨q, v⟩ : TQ)).mdifferentiableAt (by simp)
  have equiv (q : Q) (v : E) :
      Function.Bijective (mfderiv IT IC (fiberMap L) (⟨q, v⟩ : TQ)) ↔
      Function.Bijective (fderiv ℝ (fun u : E => fderiv ℝ (fun w : E => L ⟨q, w⟩) u) v) := by
    let P := fun u : E => fderiv ℝ (fun w : E => L ⟨q, w⟩) u
    let A : (E × E) →L[ℝ] E × (E →L[ℝ] ℝ) := mfderiv IT IC (fiberMap L) (⟨q, v⟩ : TQ)
    apply blockBijective A (fderiv ℝ P v)
    · intro t
      have hπ := (Bundle.hasMFDerivAt_proj (IB := IQ) (fiberMap L (⟨q, v⟩ : TQ))).comp
        (⟨q, v⟩ : TQ) (h q v).hasMFDerivAt
      have hπ' := Bundle.hasMFDerivAt_proj (IB := IQ) (⟨q, v⟩ : TQ)
      exact congrArg (fun B : (E × E) →L[ℝ] E => B t) (hπ.mfderiv.symm.trans hπ'.mfderiv)
    · intro w
      have hl : ContDiff ℝ ∞ (fun w : E => L ⟨q, w⟩) := (hL.comp (smoothFiberInclusion q)).contDiff
      have hP : DifferentiableAt ℝ P v :=
        (hl.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have ht := (h q v).hasMFDerivAt.comp v (mfderivVelocityInclusion q v)
      have hc := (mfderivMomentumInclusion q (P v)).comp v hP.hasFDerivAt.hasMFDerivAt
      exact congrArg (fun B : E →L[ℝ] E × (E →L[ℝ] ℝ) => B w) (ht.mfderiv.symm.trans hc.mfderiv)
  exact ⟨fun hb q v => (equiv q v).1 (hb ⟨q, v⟩), fun hb z => (equiv z.1 z.2).2 (hb z.1 z.2)⟩

section Forms

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  {I : ModelWithCorners ℝ X A} {J : ModelWithCorners ℝ Y B}
  [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace A M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace B N] [IsManifold J ∞ N] {k : ℕ}

-- In overlapping charts the tangent map is the ordinary derivative of the coordinate map.
private theorem inChartPull (β : (b : N) → TangentSpace J b [⋀^Fin k]→L[ℝ] ℝ)
    (f : M → N) (hf : ContMDiff I J ∞ f) (a : M) (b : N) (y : X)
    (hy : y ∈ (extChartAt I a).target)
    (hb : f ((extChartAt I a).symm y) ∈ (extChartAt J b).source) :
    let g : X → Y := extChartAt J b ∘ f ∘ (extChartAt I a).symm
    legendreFormInChart I (fun z => (β (f z)).compContinuousLinearMap (mfderiv I J f z)) a y =
      (legendreFormInChart J β b (g y)).compContinuousLinearMap (fderiv ℝ g y) := by
  intro g
  let u := (extChartAt I a).symm
  let v := (extChartAt J b).symm
  have hu := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hy)
  have hv := (contMDiffOn_extChartAt_symm (I := J) (n := ∞) b).contMDiffAt
    ((isOpen_extChartAt_target b).mem_nhds ((extChartAt J b).map_source hb))
  have hfu : ContMDiffAt 𝓘(ℝ, X) J ∞ (f ∘ u) y := (hf _).comp y hu
  have hχ : ContMDiffAt J 𝓘(ℝ, Y) ∞ (extChartAt J b) (f (u y)) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hb)
  have hg : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ g y := hχ.comp y hfu
  have he : v ∘ g =ᶠ[𝓝 y] f ∘ u := by
    filter_upwards [hfu.continuousAt ((isOpen_extChartAt_source b).mem_nhds hb)] with z hz
    exact (extChartAt J b).left_inv hz
  have hA := he.mfderiv_eq (I := 𝓘(ℝ, X)) (I' := J)
  have hd := mfderiv_comp y (hv.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hd' := mfderiv_comp y (hf _ |>.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  ext t
  change β (f (u y)) (fun i => mfderiv I J f (u y) (mfderiv 𝓘(ℝ, X) I u y (t i))) =
    β (v (g y)) (fun i => mfderiv 𝓘(ℝ, Y) J v (g y) (fderiv ℝ g y (t i)))
  have hfg : (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Y) g y : X →L[ℝ] Y) = fderiv ℝ g y := by
    rw [mfderiv_eq_fderiv]; rfl
  have he_self : v (g y) = f (u y) := he.self_of_nhds
  rw [he_self]
  congr 1
  funext i
  exact (congrArg (fun T : X →L[ℝ] Y => T (t i)) (hd'.symm.trans (hA.symm.trans hd))).trans
    (by rw [hfg]; rfl)


-- Apply naturality on the open chart target, where the two pullback expressions agree locally.
private theorem exteriorInChartPull (β : (b : N) → TangentSpace J b [⋀^Fin k]→L[ℝ] ℝ)
    (hβ : legendreSmoothForm J β) (f : M → N) (hf : ContMDiff I J ∞ f) (a : M) (y : X)
    (hy : y ∈ (extChartAt I a).target) :
    extDeriv (legendreFormInChart I
      (fun z => (β (f z)).compContinuousLinearMap (mfderiv I J f z)) a) y =
    legendreFormInChart I (fun z => (legendreExteriorDerivative J β (f z)).compContinuousLinearMap
      (mfderiv I J f z)) a y := by
  let e := extChartAt I a
  let b := f (e.symm y)
  let c := extChartAt J b
  let g : X → Y := c ∘ f ∘ e.symm
  have hu := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hy)
  have hfu := (hf _).comp y hu
  have hc : ContMDiffAt J 𝓘(ℝ, Y) ∞ c b := contMDiffAt_extChartAt
  have hg : ContDiffAt ℝ ∞ g y := (hc.comp y hfu).contDiffAt
  have he : legendreFormInChart I (fun z => (β (f z)).compContinuousLinearMap
      (mfderiv I J f z)) a =ᶠ[𝓝 y] fun u =>
      (legendreFormInChart J β b (g u)).compContinuousLinearMap (fderiv ℝ g u) := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hy,
      hfu.continuousAt ((isOpen_extChartAt_source (I := J) b).mem_nhds
        (mem_extChartAt_source (I := J) b))]
      with u hu' hb'
    exact inChartPull β f hf a b u hu' hb'
  have hβ' : DifferentiableAt ℝ (legendreFormInChart J β b) (g y) :=
    ((hβ b).contDiffAt ((isOpen_extChartAt_target b).mem_nhds
      (mem_extChartAt_target b))).differentiableAt (by simp)
  rw [he.extDeriv_eq, extDeriv_pullback hβ' hg (by simp)]
  have hd := mfderiv_comp y (hc.mdifferentiableAt (by simp)) (hfu.mdifferentiableAt (by simp))
  have hd' := mfderiv_comp y ((hf _).mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Y) g y : X →L[ℝ] Y) = _ at hd
  rw [mfderiv_eq_fderiv] at hd
  ext t
  change extDeriv (legendreFormInChart J β b) (g y) (fun i => fderiv ℝ g y (t i)) =
    extDeriv (legendreFormInChart J β b) (g y) (fun i => mfderiv J 𝓘(ℝ, Y) c b
      (mfderiv I J f (e.symm y) (mfderiv 𝓘(ℝ, X) I e.symm y (t i))))
  congr 1
  funext i
  exact (congrArg (fun T : X →L[ℝ] Y => T (t i)) (hd.trans (by rw [hd'])))

private theorem exteriorInChart (α : (a : M) → TangentSpace I a [⋀^Fin k]→L[ℝ] ℝ)
    (hα : legendreSmoothForm I α) (a : M) (y : X) (hy : y ∈ (extChartAt I a).target) :
    legendreFormInChart I (legendreExteriorDerivative I α) a y =
      extDeriv (legendreFormInChart I α a) y := by
  simpa only [id_eq, mfderiv_id] using!
    (exteriorInChartPull α hα id contMDiff_id a y hy).symm

private theorem smoothMinusExterior (α : (a : M) → TangentSpace I a [⋀^Fin k]→L[ℝ] ℝ)
    (hα : legendreSmoothForm I α) :
    legendreSmoothForm I (fun z => -legendreExteriorDerivative I α z) := by
  intro a y hy
  have hs := (hα a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hy)
  let D := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ X ℝ
  have hd := D.contDiff.contDiffAt.comp y (hs.fderiv_right (m := ∞) (by simp))
  apply hd.neg.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hy
  filter_upwards [self_mem_nhdsWithin] with u hu
  change -(legendreFormInChart I (legendreExteriorDerivative I α) a u) = -(extDeriv _ u)
  rw [exteriorInChart α hα a u hu]

private theorem closedMinusExterior (α : (a : M) → TangentSpace I a [⋀^Fin k]→L[ℝ] ℝ)
    (hα : legendreSmoothForm I α) (a : M) :
    legendreExteriorDerivative I (fun z => -legendreExteriorDerivative I α z) a = 0 := by
  let x := extChartAt I a a
  have hx := (isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target (I := I) a)
  have he : legendreFormInChart I (fun z => -legendreExteriorDerivative I α z) a =ᶠ[𝓝 x]
      (-1 : ℝ) • extDeriv (legendreFormInChart I α a) := by
    filter_upwards [hx] with y hy
    rw [neg_one_smul, Pi.neg_apply, ← exteriorInChart α hα a y hy]
    rfl
  rw [legendreExteriorDerivative, he.extDeriv_eq,
    extDeriv_fun_smul (x := x) (-1 : ℝ) (extDeriv (legendreFormInChart I α a)),
    extDeriv_extDeriv_apply ((hα a).contDiffAt hx) (by simp),
    smul_zero]
  rfl

private theorem chartCenter (α : (a : M) → TangentSpace I a [⋀^Fin k]→L[ℝ] ℝ) (a : M) :
    (legendreFormInChart I α a (extChartAt I a a) : X [⋀^Fin k]→L[ℝ] ℝ) = α a := by
  ext t
  change α ((extChartAt I a).symm (extChartAt I a a))
    (fun i => mfderiv 𝓘(ℝ, X) I (extChartAt I a).symm (extChartAt I a a) (t i)) = α a t
  have hd := mfderivWithin_range_extChartAt_symm (I := I) (x := a)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  rw [hd, extChartAt_to_inv]
  rfl

private theorem pullMinusExterior (β : (b : N) → TangentSpace J b [⋀^Fin k]→L[ℝ] ℝ)
    (hβ : legendreSmoothForm J β) (f : M → N) (hf : ContMDiff I J ∞ f) (a : M) :
    (-legendreExteriorDerivative J β (f a)).compContinuousLinearMap (mfderiv I J f a) =
      -legendreExteriorDerivative I
        (fun z => (β (f z)).compContinuousLinearMap (mfderiv I J f z)) a := by
  have h := exteriorInChartPull β hβ f hf a _ (mem_extChartAt_target (I := I) a)
  rw [chartCenter] at h
  conv_rhs => rw [legendreExteriorDerivative, mfderiv_extChartAt_self, h]
  rfl

end Forms

local notation "Pₘ" => E × (E →L[ℝ] ℝ)
private def liouville (p : CQ) : TangentSpace IC p [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
    (p.2.comp (mfderiv IC IQ (fun z : CQ => z.proj) p))

private def modelLiouville : Pₘ →L[ℝ] Pₘ [⋀^Fin 1]→L[ℝ] ℝ :=
  let one := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Pₘ) (F := ℝ) (0 : Fin 1)
  one.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).precomp ℝ).comp (ContinuousLinearMap.snd ℝ E _))

-- The derivative of projection after the inverse chart reads off the base variation.
private theorem chartLiouville (p : CQ) (y : Pₘ) (hy : y ∈ (extChartAt IC p).target) :
    legendreFormInChart IC liouville p y = modelLiouville y := by
  let e := extChartAt IC p
  let c := extChartAt IQ p.1
  let z := e.symm y
  have hcz := (e.right_inv hy)
  rw [cotangentChart] at hcz
  have hpr : c z.1 = y.1 := congrArg Prod.fst hcz
  have hcov := congrArg Prod.snd hcz
  have hz : z.1 ∈ (chartAt E p.1).source := by
    have h := e.map_target hy
    change z ∈ (extChartAt IC p).source at h
    rw [FiberBundle.extChartAt] at h
    have h' := h.2.1
    rw [← extChartAt_source (I := IQ)]
    convert h' using 1
    exact ((trivializationAt _ _ p.1).coe_fst' ((Trivialization.mem_source _).mp h.1)).symm
  have hz' : z.1 ∈ c.source := by simpa only [c, extChartAt_source] using hz
  have heq : (fun w : Pₘ => (e.symm w).proj) =ᶠ[𝓝 y] (c.symm ∘ Prod.fst) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hy] with w hw
    rw [FiberBundle.extChartAt_target] at hw
    dsimp only [e, Function.comp_apply]
    rw [FiberBundle.extChartAt]
    let t := trivializationAt (E →L[ℝ] ℝ) (fun q : Q => TV q →L[ℝ] Trivial Q ℝ q) p.1
    exact t.proj_symm_apply' (b := c.symm w.1) (x := w.2) hw.1.2
  have hyq : y.1 ∈ c.target := hpr ▸ c.map_source hz'
  have hu := (contMDiffOn_extChartAt_symm (I := IC) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hy)
  have hc := (contMDiffOn_extChartAt_symm (I := IQ) (n := ∞) p.1).contMDiffAt
    ((isOpen_extChartAt_target p.1).mem_nhds hyq)
  have hd := mfderiv_comp y ((contMDiffAt_proj (fun q : Q => TV q →L[ℝ] Trivial Q ℝ q)
    (IB := IQ) (n := ∞) (p := z)).mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  have hd' := mfderiv_comp y (hc.mdifferentiableAt (by simp))
    (differentiableAt_fst (𝕜 := ℝ) (p := y)).mdifferentiableAt
  have hmap := hd.symm.trans ((heq.mfderiv_eq (I := 𝓘(ℝ, Pₘ)) (I' := IQ)).trans hd')
  have hv := TangentBundle.symmL_trivializationAt (I := IQ) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hv
  ext t
  change z.2 (mfderiv IC IQ (fun r : CQ => r.proj) z
    (mfderiv 𝓘(ℝ, Pₘ) IC e.symm y (t 0))) = y.2 (t 0).1
  rw [← show z.2.comp ((trivializationAt E TV p.1).symmL ℝ z.1) = y.2 from hcov]
  change z.2 _ = z.2 (((trivializationAt E TV p.1).symmL ℝ z.1) (t 0).1)
  congr 1
  have hh := congrArg (fun T : Pₘ →L[ℝ] E => T (t 0)) hmap
  rw [hv, hpr]
  simpa only [mfderiv_eq_fderiv, fderiv_fst] using! hh

private theorem smoothLiouville : legendreSmoothForm IC (liouville (E := E) (Q := Q)) := by
  intro p
  exact modelLiouville.contDiff.contDiffOn.congr (chartLiouville p)

private theorem canonicalPair (p : CQ) (y : Pₘ) (hy : y ∈ (extChartAt IC p).target)
    (u v : Pₘ) : legendreFormInChart IC (fun z => -legendreExteriorDerivative IC liouville z)
      p y ![u, v] = v.2 u.1 - u.2 v.1 := by
  change -legendreFormInChart IC (legendreExteriorDerivative IC liouville) p y ![u, v] = _
  rw [exteriorInChart _ smoothLiouville p y hy]
  have he : legendreFormInChart IC liouville p =ᶠ[𝓝 y] modelLiouville :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target p).mem_nhds hy) (chartLiouville p)
  have hD : fderiv ℝ (modelLiouville (E := E) : Pₘ → Pₘ [⋀^Fin 1]→L[ℝ] ℝ) y = modelLiouville :=
    ContinuousLinearMap.fderiv (F := Pₘ [⋀^Fin 1]→L[ℝ] ℝ) (x := y) (modelLiouville (E := E))
  rw [he.extDeriv_eq, extDeriv, hD]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change -(((-1 : ℤ) ^ 0) • u.2 v.1 + ((-1 : ℤ) ^ 1) • v.2 u.1) = _
  simp [sub_eq_add_neg]

open MathlibExt.Geometry.Manifold.RiemannianMetricExistenceWanted in
private theorem canonicalNondegenerate [FiniteDimensional ℝ E]
    [T2Space Q] [SecondCountableTopology Q]
    (p : CQ) (u : TangentSpace IC p)
    (hu : ∀ v, -legendreExteriorDerivative IC liouville p ![u, v] = 0) : u = 0 := by
  have h (v : Pₘ) : v.2 u.1 - u.2 v.1 = 0 := by
    have hh := canonicalPair p _ (mem_extChartAt_target (I := IC) p) u v
    rw [chartCenter] at hh
    exact hh.symm.trans (hu v)
  change (u : Pₘ) = 0
  apply Prod.ext
  · -- Test against the vertical covector metrically dual to the base component.
    obtain ⟨g⟩ := riemannianMetricExistence (I := IQ) (M := Q)
    by_contra hn
    have hp := g.pos p.1 u.1 hn
    have hz := h (0, g.inner p.1 u.1)
    exact hp.ne' (by simpa using! hz)
  · apply ContinuousLinearMap.ext
    intro w
    change u.2 w = 0
    simpa using h (w, 0)

private theorem smoothPullLiouville (L : TQ → ℝ) (hL : ContMDiff IT 𝓘(ℝ, ℝ) ∞ L) :
    legendreSmoothForm IT (fun z => (liouville (fiberMap L z)).compContinuousLinearMap
      (mfderiv IT IC (fiberMap L) z)) := by
  intro a y hy
  let f := fiberMap L
  let e := extChartAt IT a
  let b := f (e.symm y)
  let c := extChartAt IC b
  let g : E × E → Pₘ := c ∘ f ∘ e.symm
  have hf := smoothFiberMap L hL
  have hu := (contMDiffOn_extChartAt_symm (I := IT) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hy)
  have hfu := (hf _).comp y hu
  have hc : ContMDiffAt IC 𝓘(ℝ, Pₘ) ∞ c b := contMDiffAt_extChartAt
  have hg : ContDiffAt ℝ ∞ g y := (hc.comp y hfu).contDiffAt
  let one := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × E) (F := ℝ) (0 : Fin 1)
  let C := one.toContinuousLinearEquiv.toContinuousLinearMap
  have hs := C.contDiff.contDiffAt.comp y
    (hg.snd.clm_comp (contDiffAt_const (c := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))
      |>.clm_comp (hg.fderiv_right (m := ∞) (by simp))))
  apply ContDiffAt.contDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hy,
    hfu.continuousAt ((isOpen_extChartAt_source (I := IC) b).mem_nhds (mem_extChartAt_source b))]
    with u hu' hb'
  rw [inChartPull liouville f hf a b u hu' hb']
  change (legendreFormInChart IC liouville b (g u)).compContinuousLinearMap _ = _
  rw [chartLiouville b (g u) ((extChartAt IC b).map_source hb')]
  rfl

end

/-- For a smooth, time-independent Lagrangian on the tangent bundle of a finite-dimensional
smooth configuration manifold without boundary, the fiber derivative is a smooth bundle map
to the cotangent bundle, characterized by differentiation along each velocity fiber. Its local
expression is `(q, v) ↦ (q, ∂ᵥL(q, v))`, and its energy is smooth.

The tautological form is `θ₀(p)(u) = p(dπ(u))`. In induced bundle coordinates it is `pᵢ dqⁱ`,
and `ω₀ = -dθ₀ = dqⁱ ∧ dpᵢ`. Pullback defines `θL` and `ωL`, with `ωL = -dθL`.
Regularity means that the fiber derivative is a local diffeomorphism; equivalently, the fiber
Hessian is nonsingular everywhere, in which case `ωL` is symplectic. Here nonsingularity is
expressed as bijectivity of the Hessian map from a tangent fiber to its continuous dual.

Hyperregularity means that the fiber derivative is a global smooth diffeomorphism. For every
diffeomorphism `d` witnessing this definition, the Hamiltonian `H = energy ∘ d.symm` is smooth,
its fiber derivative is `d.symm` (characterized by evaluation against all momentum variations),
and the inverse Legendre formula recovers `L`. The model space has dimension `n ≥ 1`; `Q` is
Hausdorff and second countable, as in the standard definition of a smooth manifold. Differential
forms and exterior differentiation are represented exactly in charts, using Mathlib's
normed-space API.

Sources: R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., 1978,
Chapter 3, §§3.5–3.6, Definitions 3.5.1 and 3.6.1, https://doi.org/10.1090/chel/364;
V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989,
Chapter 3, §§14–15, https://doi.org/10.1007/978-1-4757-2063-1. -/
public theorem legendreTransform_hyperregular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [SecondCountableTopology Q]
    (L : TangentBundle 𝓘(ℝ, E) Q → ℝ)
    (hL : ContMDiff ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ L) :
    let IQ := 𝓘(ℝ, E)
    let IT := IQ.prod 𝓘(ℝ, E)
    let IC := IQ.prod 𝓘(ℝ, E →L[ℝ] ℝ)
    let TQ := TangentBundle IQ Q
    let CQ := TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q)
    let FL : TQ → CQ := fun v =>
      ⟨v.proj, fderiv ℝ (fun w : TangentSpace IQ v.proj => L ⟨v.proj, w⟩) v.2⟩
    let energy : TQ → ℝ := fun v => (FL v).2 v.2 - L v
    let θ₀ : (p : CQ) → ContinuousAlternatingMap ℝ (TangentSpace IC p) ℝ (Fin 1) :=
      fun p => ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
        (p.2.comp (mfderiv IC IQ (fun z : CQ => z.proj) p))
    let ω₀ := fun p : CQ => -legendreExteriorDerivative IC θ₀ p
    let θL := fun v : TQ => (θ₀ (FL v)).compContinuousLinearMap (mfderiv IT IC FL v)
    let ωL := fun v : TQ => (ω₀ (FL v)).compContinuousLinearMap (mfderiv IT IC FL v)
    let regular := IsLocalDiffeomorph IT IC ∞ FL
    let _hyperregular := ∃ d : Diffeomorph IT IC TQ CQ ∞, (d : TQ → CQ) = FL
    ContMDiff IT IC ∞ FL ∧
    (∀ v : TQ, (FL v).proj = v.proj) ∧
    (∀ (q : Q) (v w : TangentSpace IQ q),
      HasDerivAt (fun s : ℝ => L ⟨q, v + s • w⟩) ((FL ⟨q, v⟩).2 w) 0) ∧
    (∀ (v : TQ) (y : E × E), y ∈ (extChartAt IT v).target →
      extChartAt IC (FL v) (FL ((extChartAt IT v).symm y)) =
        (y.1, fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2)) ∧
    ContMDiff IT 𝓘(ℝ, ℝ) ∞ energy ∧
    legendreSmoothForm IC θ₀ ∧ legendreSymplecticForm IC ω₀ ∧
    (∀ (p : CQ) (y : E × (E →L[ℝ] ℝ)), y ∈ (extChartAt IC p).target →
      (∀ u : E × (E →L[ℝ] ℝ), legendreFormInChart IC θ₀ p y ![u] = y.2 u.1) ∧
      ∀ u v : E × (E →L[ℝ] ℝ),
        legendreFormInChart IC ω₀ p y ![u, v] = v.2 u.1 - u.2 v.1) ∧
    legendreSmoothForm IT θL ∧ legendreSmoothForm IT ωL ∧
    (∀ v : TQ, ωL v = -legendreExteriorDerivative IT θL v) ∧
    (regular ↔ ∀ (q : Q) (v : TangentSpace IQ q),
      Function.Bijective (fderiv ℝ
        (fun u : TangentSpace IQ q => fderiv ℝ (fun w : TangentSpace IQ q => L ⟨q, w⟩) u) v)) ∧
    (regular → legendreSymplecticForm IT ωL) ∧
    ∀ (d : Diffeomorph IT IC TQ CQ ∞), (d : TQ → CQ) = FL →
      let H : CQ → ℝ := energy ∘ d.symm
      ContMDiff IC 𝓘(ℝ, ℝ) ∞ H ∧
      (∃ FH : CQ → TQ,
        ContMDiff IC IT ∞ FH ∧
        (∀ p : CQ, (FH p).proj = p.proj) ∧
        (∀ (q : Q) (p δp : TangentSpace IQ q →L[ℝ] ℝ),
          HasDerivAt (fun s : ℝ => H ⟨q, p + s • δp⟩) (δp (FH ⟨q, p⟩).2) 0) ∧
        FH = (d.symm : CQ → TQ)) ∧
      ∀ v : TQ, L v = (FL v).2 v.2 - H (FL v) := by
  intro IQ IT IC TQ CQ FL energy θ₀ ω₀ θL ωL regular hyperregular
  have hFL := smoothFiberMap L hL
  have hE := smoothEnergy L hL
  have hθ := smoothPullLiouville L hL
  have hω (v : TQ) : ωL v = -legendreExteriorDerivative IT θL v :=
    pullMinusExterior liouville smoothLiouville FL hFL v
  have hω' : ωL = fun v => -legendreExteriorDerivative IT θL v := funext hω
  have hsω : legendreSmoothForm IT ωL := hω' ▸ smoothMinusExterior θL hθ
  refine ⟨hFL, fun _ => rfl, fiberLineDeriv L hL, fiberMapChart L hL, hE, smoothLiouville,
    ⟨smoothMinusExterior θ₀ smoothLiouville, closedMinusExterior θ₀ smoothLiouville,
      canonicalNondegenerate⟩, ?_, hθ, hsω, hω, regularIff L hL (hdim.symm ▸ hn), ?_, ?_⟩
  · intro p y hy
    refine ⟨fun u => ?_, canonicalPair p y hy⟩
    have h := congrArg (fun t : _ [⋀^Fin 1]→L[ℝ] ℝ => t ![u]) (chartLiouville p y hy)
    exact h
  · intro hr
    refine ⟨hsω, hω' ▸ closedMinusExterior θL hθ, ?_⟩
    intro v u hu
    let A := mfderiv IT IC FL v
    have hA : Function.Bijective A := (hr.isInvertible_mfderiv (by simp) v).bijective
    apply hA.1
    rw [map_zero]
    apply canonicalNondegenerate (FL v)
    intro w
    obtain ⟨t, rfl⟩ := hA.2 w
    have h := hu t
    change (ω₀ (FL v)) (A ∘ ![u, t]) = 0 at h
    have ht : (A ∘ ![u, t]) = ![A u, A t] := by funext i; fin_cases i <;> rfl
    rw [ht] at h
    exact h
  · intro d hd H
    refine ⟨hE.comp d.symm.contMDiff, ⟨d.symm, d.symm.contMDiff, inverseFiber L d hd,
      inverseFiberDeriv L hL d hd, rfl⟩, ?_⟩
    intro v
    have hv : d.symm (FL v) = v := by rw [← hd]; exact d.symm_apply_apply v
    change L v = (FL v).2 v.2 - ((FL (d.symm (FL v))).2 (d.symm (FL v)).2 - L (d.symm (FL v)))
    rw [hv, sub_sub_cancel]

end WantedExt.Physics
