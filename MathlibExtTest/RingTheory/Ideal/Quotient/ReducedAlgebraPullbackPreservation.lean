/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Polynomial.Basic
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraPullbackPreservation

/-!
# Consumer tests for categorical reduction of pullbacks

The polynomial example fails to preserve its cospan. For a nilpotent quotient, the native
comparison sends the corrected representative to the two specified residue classes.
-/

noncomputable section

open CategoryTheory Limits CommAlgCat

private abbrev Line := CommAlgCat.of ℚ (Polynomial ℚ)
private abbrev Dual := CommAlgCat.of ℚ (DualNumber ℚ)
private abbrev DoubleDual := CommAlgCat.of ℚ (DualNumber (DualNumber ℚ))
private abbrev Red := reductionFunctor ℚ

private theorem eps_ne_zero : (DualNumber.eps : DualNumber ℚ) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem eps_nilpotent : IsNilpotent (DualNumber.eps : DualNumber ℚ) :=
  ⟨2, DualNumber.eps_pow_two⟩

private def atEps : Line ⟶ Dual := ofHom (Polynomial.aeval DualNumber.eps)
private def atZero : Line ⟶ Dual := ofHom (Polynomial.aeval 0)

private def missingPoint : (algPullbackCone (Red.map atEps) (Red.map atZero)).pt :=
  ⟨(Ideal.Quotient.mk (nilradical Line) Polynomial.X, 0), by
    change Ideal.Quotient.mk (nilradical Dual) (Polynomial.aeval
      (DualNumber.eps : DualNumber ℚ) Polynomial.X) = (reductionMap atZero).hom 0
    rw [Polynomial.aeval_X, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr eps_nilpotent)⟩

private theorem line_mk_injective : Function.Injective (Ideal.Quotient.mk (nilradical Line)) := by
  intro a b h
  exact sub_eq_zero.mp (IsReduced.eq_zero _ (mem_nilradical.mp (Ideal.Quotient.eq.mp h)))

example : ¬ PreservesLimit (cospan atEps atZero) Red := by
  intro hp
  obtain ⟨q, hq⟩ := (preservesLimit_cospan_reductionFunctor_iff atEps atZero).1 hp missingPoint
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hv := congrArg Subtype.val hq
  rw [reductionPullbackComparison_mk] at hv
  have ha : x.val.1 = Polynomial.X := line_mk_injective (congrArg Prod.fst hv)
  have hb : x.val.2 = 0 := line_mk_injective ((congrArg Prod.snd hv).trans
    (map_zero (Ideal.Quotient.mk (nilradical Line))).symm)
  have hc := x.property
  change Polynomial.aeval (DualNumber.eps : DualNumber ℚ) x.val.1 =
    Polynomial.aeval (0 : DualNumber ℚ) x.val.2 at hc
  rw [ha, hb, Polynomial.aeval_X, map_zero] at hc
  exact eps_ne_zero hc

private def outerAug : DoubleDual ⟶ Dual :=
  ofHom (TrivSqZeroExt.fstHom ℚ (DualNumber ℚ) (DualNumber ℚ))

private theorem outerAug_surjective : Function.Surjective outerAug := fun x ↦
  ⟨TrivSqZeroExt.inl x, rfl⟩

private theorem outerAug_nil_kernel (a : DoubleDual) (ha : outerAug a = 0) : IsNilpotent a := by
  change a.fst = 0 at ha
  refine ⟨2, ?_⟩
  rw [pow_two]
  apply TrivSqZeroExt.ext <;> simp [ha]

private def correction : DoubleDual := TrivSqZeroExt.inl (DualNumber.eps : DualNumber ℚ)
private def leftRep : DoubleDual := 1 + correction

private theorem discrepancy : outerAug leftRep - atZero 1 = DualNumber.eps := by
  change outerAug.hom (1 + correction) - atZero.hom 1 = _
  rw [map_add, map_one, map_one]
  change (1 : DualNumber ℚ) + DualNumber.eps - 1 = _
  rw [add_sub_cancel_left]

example : outerAug leftRep - atZero 1 ≠ 0 := by
  rw [discrepancy]
  exact eps_ne_zero

example : IsNilpotent correction ∧ outerAug correction = outerAug leftRep - atZero 1 :=
  ⟨eps_nilpotent.map (TrivSqZeroExt.inlHom (DualNumber ℚ) (DualNumber ℚ)), discrepancy.symm⟩

private def corrected : (algPullbackCone outerAug atZero).pt := ⟨(leftRep - correction, 1), by
  change outerAug.hom (leftRep - correction) = atZero.hom 1
  rw [map_sub]
  change outerAug leftRep - DualNumber.eps = atZero 1
  rw [← discrepancy, sub_sub_cancel]⟩

private def chosenInput : Red.obj (pullback outerAug atZero) :=
  Red.map (pullbackIsoAlgPullback outerAug atZero).inv
    (Ideal.Quotient.mk (nilradical (algPullbackCone outerAug atZero).pt) corrected)

example : IsIso (pullbackComparison Red outerAug atZero) := by
  let := preservesLimit_cospan_reductionFunctor outerAug atZero outerAug_surjective
    outerAug_nil_kernel
  rw [← PreservesPullback.iso_hom]
  infer_instance

private theorem chosenInput_projections : (pullback.fst (Red.map outerAug) (Red.map atZero))
      (pullbackComparison Red outerAug atZero chosenInput) =
      Ideal.Quotient.mk (nilradical DoubleDual) leftRep ∧
    (pullback.snd (Red.map outerAug) (Red.map atZero))
      (pullbackComparison Red outerAug atZero chosenInput) =
      Ideal.Quotient.mk (nilradical Line) 1 := by
  let q := Ideal.Quotient.mk (nilradical (algPullbackCone outerAug atZero).pt) corrected
  let e := pullbackIsoAlgPullback (Red.map outerAug) (Red.map atZero)
  have hs : e.hom (pullbackComparison Red outerAug atZero chosenInput) =
      reductionPullbackComparison outerAug atZero q := by
    let ej := pullbackIsoAlgPullback outerAug atZero
    have hmap : Red.map ej.inv ≫ Red.map ej.hom = 𝟙 _ := by
      rw [← Red.map_comp, ej.inv_hom_id, Red.map_id]
    have hq : Red.map ej.hom chosenInput = q := by
      change Red.map ej.hom (Red.map ej.inv q) = q
      exact congrArg (fun m : Red.obj (algPullbackCone outerAug atZero).pt ⟶ _ ↦ m q) hmap
    have h := congrArg (fun k : Red.obj (pullback outerAug atZero) ⟶
        (algPullbackCone (Red.map outerAug) (Red.map atZero)).pt ↦ k chosenInput)
      (pullbackComparison_reductionFunctor outerAug atZero)
    change e.hom (pullbackComparison Red outerAug atZero chosenInput) =
      reductionPullbackComparison outerAug atZero (Red.map ej.hom chosenInput) at h
    rw [hq] at h
    exact h
  have h₁ := congrArg (fun k ↦ k (pullbackComparison Red outerAug atZero chosenInput))
    (pullbackIsoAlgPullback_hom_fst (Red.map outerAug) (Red.map atZero))
  have h₂ := congrArg (fun k ↦ k (pullbackComparison Red outerAug atZero chosenInput))
    (pullbackIsoAlgPullback_hom_snd (Red.map outerAug) (Red.map atZero))
  rw [CommAlgCat.comp_apply, hs] at h₁ h₂
  have hc := reductionPullbackComparison_mk outerAug atZero corrected
  constructor
  · refine h₁.symm.trans ((congrArg Prod.fst hc).trans ?_)
    change Ideal.Quotient.mk (nilradical DoubleDual) (leftRep - correction) = _
    have hn : IsNilpotent correction :=
      eps_nilpotent.map (TrivSqZeroExt.inlHom (DualNumber ℚ) (DualNumber ℚ))
    have hz : Ideal.Quotient.mk (nilradical DoubleDual) correction = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hn)
    rw [map_sub, hz, sub_zero]
  · exact h₂.symm.trans (congrArg Prod.snd hc)

private def uncorrectedClasses : (algPullbackCone (Red.map outerAug) (Red.map atZero)).pt :=
  ⟨(Ideal.Quotient.mk (nilradical DoubleDual) leftRep,
    Ideal.Quotient.mk (nilradical Line) 1), by
    change Ideal.Quotient.mk (nilradical Dual) (outerAug leftRep) =
      Ideal.Quotient.mk (nilradical Dual) (atZero 1)
    exact Ideal.Quotient.eq.mpr (mem_nilradical.mpr (discrepancy.symm ▸ eps_nilpotent))⟩

private def chosenTarget : (pullback (Red.map outerAug) (Red.map atZero) : CommAlgCat ℚ) :=
  (pullbackIsoAlgPullback (Red.map outerAug) (Red.map atZero)).inv uncorrectedClasses

/-- The inverse of the native comparison at the uncorrected residue classes returns the
class of the corrected pair, transported to the chosen categorical pullback. -/
example :
    letI := preservesLimit_cospan_reductionFunctor outerAug atZero outerAug_surjective
      outerAug_nil_kernel
    (PreservesPullback.iso Red outerAug atZero).inv chosenTarget = chosenInput := by
  let := preservesLimit_cospan_reductionFunctor outerAug atZero outerAug_surjective
    outerAug_nil_kernel
  let e := pullbackIsoAlgPullback (Red.map outerAug) (Red.map atZero)
  have ht : e.hom chosenTarget = uncorrectedClasses := by
    change e.hom (e.inv uncorrectedClasses) = uncorrectedClasses
    exact (algEquivOfIso e).apply_symm_apply uncorrectedClasses
  have hv : e.hom (pullbackComparison Red outerAug atZero chosenInput) = uncorrectedClasses := by
    apply Subtype.ext
    have hl := congrArg (fun k ↦ k (pullbackComparison Red outerAug atZero chosenInput))
      (pullbackIsoAlgPullback_hom_fst (Red.map outerAug) (Red.map atZero))
    have hr := congrArg (fun k ↦ k (pullbackComparison Red outerAug atZero chosenInput))
      (pullbackIsoAlgPullback_hom_snd (Red.map outerAug) (Red.map atZero))
    exact Prod.ext (hl.trans chosenInput_projections.1) (hr.trans chosenInput_projections.2)
  have hc : pullbackComparison Red outerAug atZero chosenInput = chosenTarget :=
    (algEquivOfIso e).injective (hv.trans ht.symm)
  let i := PreservesPullback.iso Red outerAug atZero
  change i.inv chosenTarget = chosenInput
  rw [← hc, ← PreservesPullback.iso_hom]
  exact (algEquivOfIso i).symm_apply_apply chosenInput
