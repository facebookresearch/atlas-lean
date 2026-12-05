/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositionsPeriodBoundFrameIndependence

/-! # Integral frames and exact relative period position

Exact position is a double coset for the positive group. The actual period elements of two
framings differ by multiplication on each side by elements of that group.

Source: Fargues–Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459v4, §III.3 and §§VI.1–VI.2 (the local Hecke stack and its double cosets).
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositions

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LocalWittCoefficientFields RelativeFarguesFontaineRings MarkedUntiltingPeriodModels
open LocalCoefficientScalarFrames AnalyticTateAdicModels AffinoidPeriodRings
open AnalyticGroupTorsorSites AnalyticBundlePrestackModels AnalyticBundleModifications
open AnalyticMeromorphicCoordinates MeromorphicHeckeModels AffinoidTorsorAlgebraizationModels
open CompletedTorsorSourceFrames MeromorphicTorsorCompletion MeromorphicPeriodPositionMaps
open AlgebraicGroupPointRepresentations AnalyticProObjectSites
open MathlibExt.LinearAlgebra.LocalizedLattices

private theorem doubleCoset_invariant {H G : Type*} [Group H] [Group G] (f : H →* G)
    (a b : H) (x t : G) :
    (∃ u v : H, x = f u * t * f v) ↔ ∃ u v : H, f a * x * f b = f u * t * f v := by
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨a * u, v * b, by simp only [map_mul, mul_assoc]⟩
  · rintro ⟨u, v, h⟩
    refine ⟨a⁻¹ * u, v * b⁻¹, ?_⟩
    simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using
      congrArg (fun z => (f a)⁻¹ * z * (f b)⁻¹) h

section SourcePeriods

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (K : CoefficientData p E)
  (R : AffineRealization p) (I : IntegerPresentation p K)
  (A : RelativeFFCurveFamilies.Family p K I) {S : Base p K}
  (T : Untilting p K S) (D : UntiltingCartierModels.Divisor p K R I A T)
  (V : UntiltingCartierChartModels.PeriodChart p K R I A T D)
  {X Z : ESpace p E.field} (d : Z ⟶ X) (U : Puncture p E.field d)
  (Q : PoleChart p E.field d U)
  (B : PeriodBridge p K R I A T D V d U Q)

variable (G : Over (Spec (.of E.field))) [GrpObj G]
  (H : ∀ W : ESpace p E.field, GroupDescent p E.field G W)
  (P : PullbackPreservation p E.field G H)
  (Aq : Algebraization p E.field G H Q.space)
  (Bq : FpqcPreservesTorsors E.field G (completionBaseMap p E.field d U Q))
  (F : SourceFrames p E.field G H P d U Q Aq)
  (h : IsUnit (sectionMap p E.field Q.puncture.map Q.parameter))
  (C : MeromorphicTorsorCompletion.CompletionComparison p E.field G H P d U Q Aq Bq F h)
  (M : Hecke p E.field G H P d U)
  (left : IntegralFrame p E.field G H d U Q (originalModification p E.field G H P d U M).left)
  (right : IntegralFrame p E.field G H d U Q (originalModification p E.field G H P d U M).right)

/-- Every change of original integral frames preserves the actual relative position. -/
public theorem periodPosition_frame_independence
    [ReductiveGroupSchemeModels.IsReductive (Spec (.of E.field)) G]
    (left' : IntegralFrame p E.field G H d U Q (originalModification p E.field G H P d U M).left)
    (right' : IntegralFrame p E.field G H d U Q (originalModification p E.field G H P d U M).right)
    (μ : Cocharacter E.field G) :
    HasPeriodPosition p K R I A T D V d U Q B G H P Aq Bq F h C M left right μ ↔
      HasPeriodPosition p K R I A T D V d U Q B G H P Aq Bq F h C M left' right' μ := by
  obtain ⟨a, b, he⟩ := periodElement_changeFrames
    p K R I A T D V d U Q B G H P Aq Bq F h C M left right left' right'
  unfold HasPeriodPosition PeriodGroupPositionModels.HasRelativePosition
  rw [he]
  exact doubleCoset_invariant _ a b _ _

end SourcePeriods

end MathlibExt.AlgebraicGeometry.MeromorphicPeriodPositions
