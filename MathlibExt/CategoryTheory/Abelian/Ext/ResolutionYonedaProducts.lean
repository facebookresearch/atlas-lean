/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.CohomologyProducts
public import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# Yoneda products computed on injective resolutions

For injective resolutions I of X and J of Y, a Hom-complex cohomology class
from I to J is read in Ext(X,Y) by precomposing with the augmentation of I
and using J's injective-resolution computation. This reader is bijective:
precomposition by the augmentation is a bijection into a K-injective target.

For three resolutions, literal composition of their cohomology classes
corresponds to the Yoneda product. The two occurrences of the intermediate
augmentation cancel after localization at quasi-isomorphisms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CategoryTheory.Localization CochainComplex CochainComplex.HomComplex

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C}

private abbrev W := HomologicalComplex.quasiIso C (.up ℤ)

/-- The resolution reader precomposes with the source augmentation and
then uses the coefficient resolution's cohomology computation. -/
def injectiveYonedaReader (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) →+ Ext.{w} X Y n :=
  (J.extAddEquivCohomologyClass (X := X) (n := n)).symm.toAddMonoidHom.comp
    (CohomologyClass.bilinearComp (zero_add (n : ℤ))
      (CohomologyClass.mk (Cocycle.ofHom I.ι')))

/-- The reader retains the cocycle obtained by the source augmentation. -/
@[simp]
theorem injectiveYonedaReader_mk (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (n : ℕ) (a : Cocycle I.cochainComplex J.cochainComplex (n : ℤ)) :
    injectiveYonedaReader I J n (CohomologyClass.mk a) =
      J.extEquivCohomologyClass.symm (CohomologyClass.mk (a.precomp I.ι')) := rfl

private def localizedReaderEquiv (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (n : ℕ) : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) ≃ Ext.{w} X Y n :=
  (CohomologyClass.equivOfIsKInjective.{w}
    (K := I.cochainComplex) (L := J.cochainComplex) (n := (n : ℤ))).trans
    ((SmallShiftedHom.precompEquiv.{w} I.ι'
      (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).trans
    ((CohomologyClass.equivOfIsKInjective.{w}
      (K := (CochainComplex.singleFunctor C 0).obj X) (L := J.cochainComplex)
      (n := (n : ℤ))).symm.trans J.extEquivCohomologyClass.symm))

private theorem injectiveYonedaReader_eq_localizedReader (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    injectiveYonedaReader I J n a = localizedReaderEquiv I J n a := by
  apply J.extEquivCohomologyClass.injective
  have hr : J.extEquivCohomologyClass (injectiveYonedaReader I J n a) =
      (CohomologyClass.mk (Cocycle.ofHom I.ι')).comp a (zero_add (n : ℤ)) := by
    exact J.extEquivCohomologyClass.apply_symm_apply _
  rw [hr]
  dsimp only [localizedReaderEquiv, Equiv.trans]
  simp only [Equiv.apply_symm_apply]
  apply (CohomologyClass.equivOfIsKInjective.{w}
    (K := (CochainComplex.singleFunctor C 0).obj X) (L := J.cochainComplex)
    (n := (n : ℤ))).injective
  simp only [Equiv.apply_symm_apply]
  obtain ⟨a, rfl⟩ := CohomologyClass.mk_surjective a
  change (CohomologyClass.mk (a.precomp I.ι')).toSmallShiftedHom =
    (SmallShiftedHom.mk₀ W 0 rfl I.ι').comp
      (CohomologyClass.mk a).toSmallShiftedHom (add_zero (n : ℤ))
  exact CohomologyClass.toSmallShiftedHom_precomp I.ι' a

/-- Cohomology between the two injective resolutions identifies additively
with Ext, using their augmentations. -/
def injectiveYonedaEquiv (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) ≃+ Ext.{w} X Y n where
  toEquiv := localizedReaderEquiv I J n
  map_add' a b := by
    rw [← injectiveYonedaReader_eq_localizedReader,
      ← injectiveYonedaReader_eq_localizedReader, ← injectiveYonedaReader_eq_localizedReader]
    exact map_add (injectiveYonedaReader I J n) a b

/-- The additive equivalence keeps the original augmentation-based reader. -/
@[simp]
theorem injectiveYonedaEquiv_apply (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (n : ℕ) (a : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    injectiveYonedaEquiv I J n a = injectiveYonedaReader I J n a :=
  (injectiveYonedaReader_eq_localizedReader I J n a).symm

private theorem injectiveYonedaReader_as_small (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    injectiveYonedaReader I J n a =
      ((SmallShiftedHom.mk₀ W 0 rfl I.ι').comp a.toSmallShiftedHom (add_zero (n : ℤ))).comp
        (SmallShiftedHom.mk₀Inv 0 rfl J.ι'
          (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)) (zero_add (n : ℤ)) := by
  rw [injectiveYonedaReader_eq_localizedReader]
  dsimp only [localizedReaderEquiv, InjectiveResolution.extEquivCohomologyClass,
    Equiv.trans, Equiv.symm]
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem cancelAugmentation (J : InjectiveResolution Y) {p q r : ℤ}
    (a : SmallShiftedHom.{w} W ((CochainComplex.singleFunctor C 0).obj X)
      J.cochainComplex p)
    (b : SmallShiftedHom.{w} W J.cochainComplex ((CochainComplex.singleFunctor C 0).obj Z) q)
    (h : q + p = r) :
    (a.comp (SmallShiftedHom.mk₀Inv 0 rfl J.ι'
        (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)) (zero_add p)).comp
      ((SmallShiftedHom.mk₀ W 0 rfl J.ι').comp b (add_zero q)) h = a.comp b h := by
  let invAug := SmallShiftedHom.mk₀Inv (W := W) 0 rfl J.ι'
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)
  let aug := SmallShiftedHom.mk₀ W 0 rfl J.ι'
  change (a.comp invAug (zero_add p)).comp (aug.comp b (add_zero q)) h = _
  rw [SmallShiftedHom.comp_assoc (a₁₂ := p) (a₂₃ := q) (a := r) a invAug (aug.comp b (add_zero q))
    (zero_add p) (add_zero q) (by omega)]
  rw [← SmallShiftedHom.comp_assoc (a₁₂ := 0) (a₂₃ := q) (a := q)
    invAug aug b (zero_add 0) (add_zero q) (by omega)]
  simp only [invAug, aug, SmallShiftedHom.mk₀Inv_comp_mk₀, SmallShiftedHom.mk₀_id_comp]

/-- Literal product of resolution cohomology classes is read as the Yoneda
product, in every pair of nonnegative degrees. -/
theorem injectiveYonedaReader_comp (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (K : InjectiveResolution Z) (p q : ℕ)
    (a : CohomologyClass I.cochainComplex J.cochainComplex (p : ℤ))
    (b : CohomologyClass J.cochainComplex K.cochainComplex (q : ℤ)) :
    injectiveYonedaReader I K (p + q) (a.comp b (by omega)) =
      (injectiveYonedaReader I J p a).comp (injectiveYonedaReader J K q b) rfl := by
  rw [injectiveYonedaReader_as_small, injectiveYonedaReader_as_small,
    injectiveYonedaReader_as_small, CohomologyClass.toSmallShiftedHom_comp]
  let a' := a.toSmallShiftedHom
  let b' := b.toSmallShiftedHom
  let augI := SmallShiftedHom.mk₀ W 0 rfl I.ι'
  let augJ := SmallShiftedHom.mk₀ W 0 rfl J.ι'
  let invK := SmallShiftedHom.mk₀Inv (W := W) 0 rfl K.ι'
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)
  let invJ := SmallShiftedHom.mk₀Inv (W := W) 0 rfl J.ι'
    (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)
  change (augI.comp (a'.comp b' (by omega)) (by omega)).comp invK (by omega) =
    ((augI.comp a' (by omega)).comp invJ (by omega)).comp
      ((augJ.comp b' (by omega)).comp invK (by omega)) (by omega)
  have hk := SmallShiftedHom.comp_assoc (a₁₂ := (q : ℤ)) (a₂₃ := (q : ℤ)) (a := (q : ℤ))
    augJ b' invK (by omega) (by omega) (by omega)
  rw [hk, cancelAugmentation J (augI.comp a' (by omega)) (b'.comp invK (by omega))]
  calc
    _ = (((augI.comp a' (by omega)).comp b' (by omega)).comp invK (by omega)) :=
      congrArg (fun f : SmallShiftedHom.{w} W ((CochainComplex.singleFunctor C 0).obj X)
        K.cochainComplex ((p + q : ℕ) : ℤ) => f.comp invK (zero_add _))
        (SmallShiftedHom.comp_assoc (a₁₂ := (p : ℤ)) (a₂₃ := ((p + q : ℕ) : ℤ))
          (a := ((p + q : ℕ) : ℤ)) augI a' b' (by omega) (by omega) (by omega)).symm
    _ = _ := SmallShiftedHom.comp_assoc (a₁₂ := ((p + q : ℕ) : ℤ)) (a₂₃ := (q : ℤ))
      (a := ((p + q : ℕ) : ℤ)) (augI.comp a' (by omega)) b' invK
      (by omega) (by omega) (by omega)

/-- The inverse reader constructs resolution products from two Ext classes. -/
theorem injectiveYonedaEquiv_symm_comp (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (K : InjectiveResolution Z) (p q : ℕ) (α : Ext X Y p) (β : Ext Y Z q) :
    (injectiveYonedaEquiv I K (p + q)).symm (α.comp β rfl) =
      ((injectiveYonedaEquiv I J p).symm α).comp ((injectiveYonedaEquiv J K q).symm β)
        (by omega) := by
  apply (injectiveYonedaEquiv I K (p + q)).injective
  simp only [AddEquiv.apply_symm_apply, injectiveYonedaEquiv_apply,
    injectiveYonedaReader_comp]
  simp only [← injectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply]

end CategoryTheory.Abelian.Ext
