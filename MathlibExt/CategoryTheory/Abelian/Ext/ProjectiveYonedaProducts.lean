/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyProducts
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Yoneda products computed on projective resolutions

The augmentation of the target resolution sends a homogeneous cohomology
class between projective resolutions to an Ext class. This map is an
additive equivalence: projective resolutions are K-projective, and both
augmentations are quasi-isomorphisms.

Products are computed by composing the homogeneous lifts. The intermediate
augmentation and its inverse cancel in the localized category. In
particular, a positive-degree lift acts on a resolution cocycle by its
component at the sum of the two degrees.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CategoryTheory.Localization CochainComplex CochainComplex.HomComplex

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C}

private abbrev W := HomologicalComplex.quasiIso C (.up ℤ)

/-- A homogeneous map of projective resolutions is read through the target augmentation. -/
def projectiveYonedaReader (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) →+ Ext.{w} X Y n where
  toFun a := P.extAddEquivCohomologyClass.symm
    (a.comp (CohomologyClass.mk (Cocycle.ofHom Q.π')) (add_zero (n : ℤ)))
  map_zero' := by simp
  map_add' a b := by simp

/-- The reader preserves the cocycle obtained by the target augmentation. -/
@[simp]
theorem projectiveYonedaReader_mk (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (n : ℕ) (a : Cocycle P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaReader P Q n (CohomologyClass.mk a) =
      P.extEquivCohomologyClass.symm (CohomologyClass.mk (a.postcomp Q.π')) := rfl

private def localizedProjectiveReader (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (n : ℕ) : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) ≃ Ext.{w} X Y n :=
  (CohomologyClass.equivOfIsKProjective.{w}
    (K := P.cochainComplex) (L := Q.cochainComplex) (n := (n : ℤ))).trans
    ((SmallShiftedHom.postcompEquiv.{w} Q.π'
      (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).trans
    ((CohomologyClass.equivOfIsKProjective.{w}
      (K := P.cochainComplex) (L := (CochainComplex.singleFunctor C 0).obj Y)
      (n := (n : ℤ))).symm.trans
    (P.extEquivCohomologyClass (Y := Y) (n := n)).symm))

private theorem projectiveYonedaReader_eq_localized (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaReader P Q n a = localizedProjectiveReader P Q n a := by
  apply P.extEquivCohomologyClass.injective
  apply (CohomologyClass.equivOfIsKProjective.{w}
    (K := P.cochainComplex) (L := (CochainComplex.singleFunctor C 0).obj Y)
    (n := (n : ℤ))).injective
  have hr : P.extEquivCohomologyClass (projectiveYonedaReader P Q n a) =
      a.comp (CohomologyClass.mk (Cocycle.ofHom Q.π')) (add_zero (n : ℤ)) := by
    simp only [projectiveYonedaReader, AddEquiv.apply_symm_apply]
  rw [hr]
  change (a.comp (CohomologyClass.mk (Cocycle.ofHom Q.π')) (add_zero (n : ℤ))).toSmallShiftedHom = _
  rw [CohomologyClass.toSmallShiftedHom_comp]
  dsimp only [localizedProjectiveReader, Equiv.trans, Equiv.symm]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- Cohomology classes between two projective resolutions compute Ext additively. -/
def projectiveYonedaEquiv (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) (n : ℕ) :
    CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) ≃+ Ext.{w} X Y n where
  toEquiv := localizedProjectiveReader P Q n
  map_add' a b := by
    rw [← projectiveYonedaReader_eq_localized,
      ← projectiveYonedaReader_eq_localized, ← projectiveYonedaReader_eq_localized]
    exact map_add (projectiveYonedaReader P Q n) a b

@[simp]
theorem projectiveYonedaEquiv_apply (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (n : ℕ) (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaEquiv P Q n a = projectiveYonedaReader P Q n a :=
  (projectiveYonedaReader_eq_localized P Q n a).symm

private theorem projectiveYonedaReader_as_small (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    projectiveYonedaReader P Q n a =
      ((SmallShiftedHom.mk₀Inv 0 rfl P.π'
        (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).comp
        a.toSmallShiftedHom (add_zero (n : ℤ))).comp
          (SmallShiftedHom.mk₀ W 0 rfl Q.π') (zero_add (n : ℤ)) := by
  rw [projectiveYonedaReader_eq_localized]
  dsimp only [localizedProjectiveReader, ProjectiveResolution.extEquivCohomologyClass,
    Equiv.trans, Equiv.symm]
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem projectiveExtReader_as_small (P : ProjectiveResolution X) (n : ℕ)
    (a : CohomologyClass P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)) :
    P.extEquivCohomologyClass.symm a =
      (SmallShiftedHom.mk₀Inv 0 rfl P.π'
        (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).comp
        a.toSmallShiftedHom (add_zero (n : ℤ)) := by
  dsimp only [ProjectiveResolution.extEquivCohomologyClass, Equiv.trans, Equiv.symm]
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem cancelProjectiveAugmentation (Q : ProjectiveResolution Y) {p q r : ℤ}
    (a : SmallShiftedHom.{w} W ((CochainComplex.singleFunctor C 0).obj X) Q.cochainComplex p)
    (b : SmallShiftedHom.{w} W Q.cochainComplex ((CochainComplex.singleFunctor C 0).obj Z) q)
    (h : q + p = r) :
    (a.comp (SmallShiftedHom.mk₀ W 0 rfl Q.π') (zero_add p)).comp
      ((SmallShiftedHom.mk₀Inv 0 rfl Q.π'
        (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).comp b (add_zero q)) h =
      a.comp b h := by
  let aug := SmallShiftedHom.mk₀ W 0 rfl Q.π'
  let invAug := SmallShiftedHom.mk₀Inv (W := W) 0 rfl Q.π'
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)
  change (a.comp aug (zero_add p)).comp (invAug.comp b (add_zero q)) h = _
  rw [SmallShiftedHom.comp_assoc (a₁₂ := p) (a₂₃ := q) (a := r)
    a aug (invAug.comp b (add_zero q)) (zero_add p) (add_zero q) (by omega)]
  rw [← SmallShiftedHom.comp_assoc (a₁₂ := 0) (a₂₃ := q) (a := q)
    aug invAug b (zero_add 0) (add_zero q) (by omega)]
  simp only [aug, invAug, SmallShiftedHom.mk₀_comp_mk₀Inv, SmallShiftedHom.mk₀_id_comp]

/-- A homogeneous lift computes multiplication by an arbitrary Ext class on its right. -/
theorem projectiveYonedaReader_comp_ext (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (p q : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (p : ℤ))
    (b : CohomologyClass Q.cochainComplex ((CochainComplex.singleFunctor C 0).obj Z) (q : ℤ)) :
    (projectiveYonedaReader P Q p a).comp (Q.extEquivCohomologyClass.symm b) rfl =
      P.extEquivCohomologyClass.symm (a.comp b (by omega)) := by
  rw [projectiveYonedaReader_as_small, projectiveExtReader_as_small,
    projectiveExtReader_as_small, CohomologyClass.toSmallShiftedHom_comp]
  let invP := SmallShiftedHom.mk₀Inv (W := W) 0 rfl P.π'
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)
  let a' := a.toSmallShiftedHom
  let b' := b.toSmallShiftedHom
  let augQ := SmallShiftedHom.mk₀ W 0 rfl Q.π'
  let invQ := SmallShiftedHom.mk₀Inv (W := W) 0 rfl Q.π'
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)
  change ((invP.comp a' (by omega)).comp augQ (by omega)).comp
      (invQ.comp b' (by omega)) (by omega) = invP.comp (a'.comp b' (by omega)) (by omega)
  rw [cancelProjectiveAugmentation Q (invP.comp a' (by omega)) b']
  exact SmallShiftedHom.comp_assoc (a₁₂ := (p : ℤ)) (a₂₃ := ((p + q : ℕ) : ℤ))
    (a := ((p + q : ℕ) : ℤ)) invP a' b' (by omega) (by omega) (by omega)

/-- Composition of homogeneous projective lifts gives the Yoneda product in all degrees. -/
theorem projectiveYonedaReader_comp (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (R : ProjectiveResolution Z) (p q : ℕ)
    (a : CohomologyClass P.cochainComplex Q.cochainComplex (p : ℤ))
    (b : CohomologyClass Q.cochainComplex R.cochainComplex (q : ℤ)) :
    projectiveYonedaReader P R (p + q) (a.comp b (by omega)) =
      (projectiveYonedaReader P Q p a).comp (projectiveYonedaReader Q R q b) rfl := by
  change P.extEquivCohomologyClass.symm
      ((a.comp b (by omega)).comp (CohomologyClass.mk (Cocycle.ofHom R.π')) (by omega)) = _
  rw [projectiveYonedaReader_comp_ext]
  apply congrArg P.extEquivCohomologyClass.symm
  exact CohomologyClass.comp_assoc a b (CohomologyClass.mk (Cocycle.ofHom R.π'))
    (by omega) (by omega) (by omega)

/-- The inverse projective comparison retains the homogeneous product of the chosen lifts. -/
theorem projectiveYonedaEquiv_symm_comp (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (R : ProjectiveResolution Z)
    (p q : ℕ) (a : Ext X Y p) (b : Ext Y Z q) :
    (projectiveYonedaEquiv P R (p + q)).symm (a.comp b rfl) =
      ((projectiveYonedaEquiv P Q p).symm a).comp
        ((projectiveYonedaEquiv Q R q).symm b) (by omega) := by
  apply (projectiveYonedaEquiv P R (p + q)).injective
  simp only [AddEquiv.apply_symm_apply, projectiveYonedaEquiv_apply,
    projectiveYonedaReader_comp]
  simp only [← projectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply]

end CategoryTheory.Abelian.Ext
