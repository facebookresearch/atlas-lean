/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeMapIso

/-! The quotient by one of two independent dual-number directions is inverted by shape.
A quotient of the split real algebra that kills one real factor misses a reduced-stage point. -/

noncomputable section

open CategoryTheory CommAlgCat Opposite SyntheticDifferentialGeometry.Affine

namespace ShapeMapIsoTest

private abbrev Scalar := CommAlgCat.of ℝ ℝ
private abbrev RedScalar := (reductionFunctor ℝ).obj Scalar
private abbrev Stage : Locusᵒᵖ := op (op Scalar)

private abbrev shapedQuotientMap {A : Type} [CommRing A] [Algebra ℝ A] (I : Ideal A) :=
  infinitesimalShape.map (uliftYoneda.{0}.map (ofHom (Ideal.Quotient.mkₐ ℝ I)).op)

private theorem redScalar_one_ne_zero : (1 : RedScalar) ≠ 0 := by
  intro h
  let : IsReduced Scalar := (inferInstance : IsReduced ℝ)
  let e : RedScalar ⟶ Scalar := reductionLift (𝟙 Scalar)
  exact (one_ne_zero : (1 : ℝ) ≠ 0)
    ((map_one e.hom).symm.trans ((congrArg e h).trans (map_zero e.hom)))

private abbrev Dual := DualNumber ℝ
private abbrev DualPair := Dual × Dual
private abbrev leftEps : DualPair := (DualNumber.eps, 0)
private abbrev rightEps : DualPair := (0, DualNumber.eps)
private abbrev nilIdeal : Ideal DualPair := Ideal.span {leftEps}

private theorem eps_ne_zero : (DualNumber.eps : Dual) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem leftEps_square : leftEps ^ 2 = 0 := by
  change ((DualNumber.eps : Dual) ^ 2, (0 : Dual) ^ 2) = (0, 0)
  rw [DualNumber.eps_pow_two, zero_pow two_ne_zero]

private theorem nilIdeal_le : nilIdeal ≤ nilradical DualPair := by
  apply Ideal.span_le.mpr
  rintro _ (rfl : _ = leftEps)
  exact mem_nilradical.mpr ⟨2, leftEps_square⟩

example : nilIdeal ≠ ⊥ := by
  intro h
  have he : leftEps ∈ nilIdeal := Ideal.mem_span_singleton_self _
  rw [h, Ideal.mem_bot] at he
  exact eps_ne_zero (congrArg Prod.fst he)

private def rightProjection : DualPair →ₐ[ℝ] Dual := AlgHom.snd ℝ Dual Dual

private theorem rightProjection_kills_nilIdeal :
    nilIdeal ≤ RingHom.ker rightProjection.toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ (rfl : _ = leftEps)
  rfl

private def rightLift : DualPair ⧸ nilIdeal →ₐ[ℝ] Dual :=
  Ideal.Quotient.liftₐ nilIdeal rightProjection
    (fun _ ha ↦ RingHom.mem_ker.mp (rightProjection_kills_nilIdeal ha))

example : Ideal.Quotient.mk nilIdeal rightEps ≠ 0 := by
  intro h
  have hv := congrArg rightLift h
  change (DualNumber.eps : Dual) = rightLift 0 at hv
  exact eps_ne_zero (hv.trans (map_zero rightLift))

private def quotientPoint : of ℝ (DualPair ⧸ nilIdeal) ⟶ RedScalar :=
  ofHom ((TrivSqZeroExt.fstHom ℝ ℝ ℝ).comp rightLift) ≫ (reductionUnit ℝ).app Scalar

example : ((shapedQuotientMap nilIdeal).app Stage (ULift.up quotientPoint.op)).down.unop
    ((0, 1) : DualPair) = 1 := by
  change (reductionUnit ℝ).app Scalar 1 = 1
  exact map_one ((reductionUnit ℝ).app Scalar).hom

private theorem nil_stage_bijective (U : Locusᵒᵖ) :
    Function.Bijective ((shapedQuotientMap nilIdeal).app U) := by
  constructor
  · intro a b h
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    apply Ideal.Quotient.algHom_ext
    exact congrArg (fun z ↦ z.down.unop.hom) h
  · intro x
    let V := (reductionFunctor ℝ).obj U.unop.unop
    have hred : IsReduced (U.unop.unop ⧸ nilradical U.unop.unop) :=
      isReduced_reduction U.unop.unop
    let f : of ℝ DualPair ⟶ V := x.down.unop
    let f' : of ℝ (DualPair ⧸ nilIdeal) ⟶ V :=
      ofHom (Ideal.Quotient.liftₐ nilIdeal f.hom fun _ ha ↦
        @IsReduced.eq_zero _ _ _ hred _ ((mem_nilradical.mp (nilIdeal_le ha)).map f.hom))
    refine ⟨ULift.up f'.op, ?_⟩
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    exact CommAlgCat.hom_ext (Ideal.Quotient.liftₐ_comp _ _ _)

example : IsIso (shapedQuotientMap nilIdeal) := by
  have (U : Locusᵒᵖ) : IsIso ((shapedQuotientMap nilIdeal).app U) :=
    (isIso_iff_bijective _).2 (nil_stage_bijective U)
  exact NatIso.isIso_of_isIso_app _

private theorem nilQuotient_inverted_by_criterion : IsIso (shapedQuotientMap nilIdeal) :=
  (isIso_shapeMap_uliftYoneda_quotient_iff nilIdeal).2 nilIdeal_le

private abbrev Split := ℝ × ℝ
private abbrev marker : Split := (1, 0)
private abbrev realIdeal : Ideal Split := Ideal.span {marker}

private def survivingPoint : of ℝ Split ⟶ RedScalar :=
  ofHom (AlgHom.fst ℝ ℝ ℝ) ≫ (reductionUnit ℝ).app Scalar

private theorem survivingPoint_marker : survivingPoint marker = 1 :=
  map_one ((reductionUnit ℝ).app Scalar).hom

private theorem marker_not_nilpotent : marker ∉ nilradical Split := by
  intro h
  have hn : IsNilpotent (1 : ℝ) := (mem_nilradical.mp h).map (AlgHom.fst ℝ ℝ ℝ)
  exact one_ne_zero (IsReduced.eq_zero _ hn)

example : ¬ realIdeal ≤ nilradical Split :=
  fun h ↦ marker_not_nilpotent (h (Ideal.mem_span_singleton_self _))

private theorem survivingPoint_not_in_image :
    ¬ ∃ x, (shapedQuotientMap realIdeal).app Stage x = ULift.up survivingPoint.op := by
  rintro ⟨x, hx⟩
  have h := congrArg (fun y ↦ y.down.unop marker) hx
  change x.down.unop (Ideal.Quotient.mk realIdeal marker) = survivingPoint marker at h
  have hz : Ideal.Quotient.mk realIdeal marker = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [hz, survivingPoint_marker] at h
  exact redScalar_one_ne_zero (h.symm.trans (map_zero x.down.unop.hom))

example : ¬ IsIso (shapedQuotientMap realIdeal) := by
  intro h
  let := h
  have hi : IsIso ((shapedQuotientMap realIdeal).app Stage) := inferInstance
  exact survivingPoint_not_in_image (((isIso_iff_bijective _).mp hi).2 (ULift.up survivingPoint.op))

end ShapeMapIsoTest
