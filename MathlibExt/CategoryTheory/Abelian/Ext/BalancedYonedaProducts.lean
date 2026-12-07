/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionYonedaProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientDimensionShiftProducts
public import Mathlib.CategoryTheory.Abelian.Projective.Extend

/-!
# Yoneda products in mixed projective/injective models

The composite from a projective resolution through its resolved object to
an injective resolution is a quasi-isomorphism. Precomposition by this map
identifies their Hom-complex cohomology with any injective-resolution target.
Composing this identification with the injective-resolution reader gives
the mixed projective/injective Ext computation.

To compose two mixed-model classes, lift the middle projective source to
its injective resolution and compose the two cocycles. This product is
associative and is read as the Yoneda product in every pair of degrees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CategoryTheory.Localization CochainComplex CochainComplex.HomComplex

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z T : C}

private abbrev W := HomologicalComplex.quasiIso C (.up ℤ)

/-- The projective-to-injective comparison uses the two resolution augmentations. -/
def resolutionComparison (P : ProjectiveResolution X) (I : InjectiveResolution X) :
    P.cochainComplex ⟶ I.cochainComplex := P.π' ≫ I.ι'

instance resolutionComparison_quasiIso (P : ProjectiveResolution X) (I : InjectiveResolution X) :
    QuasiIso (resolutionComparison P I) := by
  dsimp only [resolutionComparison]
  infer_instance

private def comparisonAction (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (n : ℕ) :
    CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) →+
      CohomologyClass P.cochainComplex J.cochainComplex (n : ℤ) :=
  CohomologyClass.bilinearComp (zero_add (n : ℤ))
    (CohomologyClass.mk (Cocycle.ofHom (resolutionComparison P I)))

private def localizedComparisonEquiv (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (n : ℕ) :
    CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) ≃
      CohomologyClass P.cochainComplex J.cochainComplex (n : ℤ) :=
  (CohomologyClass.equivOfIsKInjective.{w}
    (K := I.cochainComplex) (L := J.cochainComplex) (n := (n : ℤ))).trans
    ((SmallShiftedHom.precompEquiv.{w} (resolutionComparison P I)
      (by rw [HomologicalComplex.mem_quasiIso_iff]; infer_instance)).trans
      (CohomologyClass.equivOfIsKInjective.{w}
        (K := P.cochainComplex) (L := J.cochainComplex) (n := (n : ℤ))).symm)

private theorem comparisonAction_eq_localized (P : ProjectiveResolution X)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    comparisonAction P I J n a = localizedComparisonEquiv P I J n a := by
  apply (CohomologyClass.equivOfIsKInjective.{w}
    (K := P.cochainComplex) (L := J.cochainComplex) (n := (n : ℤ))).injective
  dsimp only [localizedComparisonEquiv, Equiv.trans]
  simp only [Equiv.apply_symm_apply]
  obtain ⟨a, rfl⟩ := CohomologyClass.mk_surjective a
  change (CohomologyClass.mk (a.precomp (resolutionComparison P I))).toSmallShiftedHom =
    (SmallShiftedHom.mk₀ W 0 rfl (resolutionComparison P I)).comp
      (CohomologyClass.mk a).toSmallShiftedHom (add_zero (n : ℤ))
  exact CohomologyClass.toSmallShiftedHom_precomp (resolutionComparison P I) a

/-- Precomposition by the resolution comparison is an additive equivalence
into the injective-resolution target. -/
def resolutionComparisonEquiv (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (n : ℕ) :
    CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ) ≃+
      CohomologyClass P.cochainComplex J.cochainComplex (n : ℤ) where
  toEquiv := localizedComparisonEquiv P I J n
  map_add' a b := by
    rw [← comparisonAction_eq_localized, ← comparisonAction_eq_localized,
      ← comparisonAction_eq_localized]
    exact map_add (comparisonAction P I J n) a b

/-- The comparison equivalence retains precomposition by P → X → I. -/
@[simp]
theorem resolutionComparisonEquiv_apply (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (n : ℕ)
    (a : CohomologyClass I.cochainComplex J.cochainComplex (n : ℤ)) :
    resolutionComparisonEquiv P I J n a =
      (CohomologyClass.mk (Cocycle.ofHom (resolutionComparison P I))).comp a (zero_add (n : ℤ)) :=
  (comparisonAction_eq_localized P I J n a).symm

/-- Mixed projective/injective cohomology identifies with Ext through the
projective-to-injective comparison and the injective-resolution reader. -/
def balancedYonedaEquiv (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (J : InjectiveResolution Y) (n : ℕ) :
    CohomologyClass P.cochainComplex J.cochainComplex (n : ℤ) ≃+ Ext.{w} X Y n :=
  (resolutionComparisonEquiv P I J n).symm.trans (injectiveYonedaEquiv I J n)

/-- A mixed-model product lifts its middle source to an injective resolution
and uses homogeneous cocycle composition. -/
def balancedYonedaProduct (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (Q : ProjectiveResolution Y) (J : InjectiveResolution Y) (K : InjectiveResolution Z)
    {p q r : ℕ} (h : p + q = r)
    (a : CohomologyClass P.cochainComplex J.cochainComplex (p : ℤ))
    (b : CohomologyClass Q.cochainComplex K.cochainComplex (q : ℤ)) :
    CohomologyClass P.cochainComplex K.cochainComplex (r : ℤ) :=
  resolutionComparisonEquiv P I K r
    (((resolutionComparisonEquiv P I J p).symm a).comp
      ((resolutionComparisonEquiv Q J K q).symm b) (by omega))

/-- Only the middle factor needs a lift in the computing formula: the first
mixed-model class then composes with that lifted class directly. -/
theorem balancedYonedaProduct_eq_middleLift (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (Q : ProjectiveResolution Y) (J : InjectiveResolution Y) (K : InjectiveResolution Z)
    {p q r : ℕ} (h : p + q = r)
    (a : CohomologyClass P.cochainComplex J.cochainComplex (p : ℤ))
    (b : CohomologyClass Q.cochainComplex K.cochainComplex (q : ℤ)) :
    balancedYonedaProduct P I Q J K h a b =
      a.comp ((resolutionComparisonEquiv Q J K q).symm b) (by omega) := by
  let a' := (resolutionComparisonEquiv P I J p).symm a
  let b' := (resolutionComparisonEquiv Q J K q).symm b
  change resolutionComparisonEquiv P I K r (a'.comp b' (by omega)) = a.comp b' (by omega)
  rw [resolutionComparisonEquiv_apply]
  have hc := CohomologyClass.comp_assoc (ab := (p : ℤ)) (bc := (r : ℤ)) (abc := (r : ℤ))
    (CohomologyClass.mk (Cocycle.ofHom (resolutionComparison P I))) a' b'
    (zero_add (p : ℤ)) (by omega) (by omega)
  rw [← hc, ← resolutionComparisonEquiv_apply]
  rw [show resolutionComparisonEquiv P I J p a' = a from
    (resolutionComparisonEquiv P I J p).apply_symm_apply a]

/-- The mixed-model product is read as the same Yoneda product in Ext. -/
theorem balancedYonedaEquiv_product (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (Q : ProjectiveResolution Y) (J : InjectiveResolution Y) (K : InjectiveResolution Z)
    {p q r : ℕ} (h : p + q = r)
    (a : CohomologyClass P.cochainComplex J.cochainComplex (p : ℤ))
    (b : CohomologyClass Q.cochainComplex K.cochainComplex (q : ℤ)) :
    balancedYonedaEquiv P I K r (balancedYonedaProduct P I Q J K h a b) =
      (balancedYonedaEquiv P I J p a).comp (balancedYonedaEquiv Q J K q b) h := by
  subst r
  dsimp only [balancedYonedaProduct, balancedYonedaEquiv, AddEquiv.trans]
  rw [AddEquiv.symm_apply_apply]
  simp only [injectiveYonedaEquiv_apply]
  exact injectiveYonedaReader_comp I J K p q _ _

/-- Mixed-model products are associative with the same degrees and order
as the Yoneda product. -/
theorem balancedYonedaProduct_assoc
    (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (Q : ProjectiveResolution Y) (J : InjectiveResolution Y)
    (R : ProjectiveResolution Z) (K : InjectiveResolution Z) (L : InjectiveResolution T)
    {a b c ab bc abc : ℕ} (hab : a + b = ab) (hbc : b + c = bc) (h : a + b + c = abc)
    (x : CohomologyClass P.cochainComplex J.cochainComplex (a : ℤ))
    (y : CohomologyClass Q.cochainComplex K.cochainComplex (b : ℤ))
    (z : CohomologyClass R.cochainComplex L.cochainComplex (c : ℤ)) :
    balancedYonedaProduct P I R K L (show ab + c = abc by omega)
        (balancedYonedaProduct P I Q J K hab x y) z =
      balancedYonedaProduct P I Q J L (show a + bc = abc by omega) x
        (balancedYonedaProduct Q J R K L hbc y z) := by
  apply (balancedYonedaEquiv P I L abc).injective
  simp only [balancedYonedaEquiv_product]
  exact comp_assoc _ _ _ hab hbc h

section DimensionShift

variable {S U : ShortComplex C}

/-- Source dimension shifting in mixed models is computed by the standard
connecting map through the two mixed-model readers. -/
def balancedSourceDimensionShift (hS : S.ShortExact) [Projective S.X₂]
    (P₁ : ProjectiveResolution S.X₁) (I₁ : InjectiveResolution S.X₁)
    (P₃ : ProjectiveResolution S.X₃) (I₃ : InjectiveResolution S.X₃)
    (J : InjectiveResolution Y) (n : ℕ) (hn : 0 < n) :
    CohomologyClass P₁.cochainComplex J.cochainComplex (n : ℤ) ≃+
      CohomologyClass P₃.cochainComplex J.cochainComplex ((n + 1 : ℕ) : ℤ) :=
  (balancedYonedaEquiv P₁ I₁ J n).trans
    ((Iso.addCommGroupIsoToAddEquiv (standardDimensionShiftIso hS Y n hn)).trans
      (balancedYonedaEquiv P₃ I₃ J (n + 1)).symm)

/-- The source-shift computing square keeps the standard degree-(n+1) sign. -/
@[simp]
theorem balancedSourceDimensionShift_reader (hS : S.ShortExact) [Projective S.X₂]
    (P₁ : ProjectiveResolution S.X₁) (I₁ : InjectiveResolution S.X₁)
    (P₃ : ProjectiveResolution S.X₃) (I₃ : InjectiveResolution S.X₃)
    (J : InjectiveResolution Y) (n : ℕ) (hn : 0 < n)
    (a : CohomologyClass P₁.cochainComplex J.cochainComplex (n : ℤ)) :
    balancedYonedaEquiv P₃ I₃ J (n + 1)
        (balancedSourceDimensionShift hS P₁ I₁ P₃ I₃ J n hn a) =
      Ext.δ hS n (n + 1) rfl (balancedYonedaEquiv P₁ I₁ J n a) := by
  dsimp only [balancedSourceDimensionShift, AddEquiv.trans]
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- Coefficient dimension shifting in mixed models is computed by the
unsigned coefficient connecting map. -/
def balancedCoefficientDimensionShift (hU : U.ShortExact) [Injective U.X₂]
    (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (J₃ : InjectiveResolution U.X₃) (J₁ : InjectiveResolution U.X₁)
    (n : ℕ) (hn : 0 < n) :
    CohomologyClass P.cochainComplex J₃.cochainComplex (n : ℤ) ≃+
      CohomologyClass P.cochainComplex J₁.cochainComplex ((n + 1 : ℕ) : ℤ) :=
  (balancedYonedaEquiv P I J₃ n).trans
    ((Iso.addCommGroupIsoToAddEquiv (coefficientDimensionShiftIso hU X n hn)).trans
      (balancedYonedaEquiv P I J₁ (n + 1)).symm)

/-- The coefficient-shift computing square keeps the right Yoneda product
with the coefficient extension class. -/
@[simp]
theorem balancedCoefficientDimensionShift_reader (hU : U.ShortExact) [Injective U.X₂]
    (P : ProjectiveResolution X) (I : InjectiveResolution X)
    (J₃ : InjectiveResolution U.X₃) (J₁ : InjectiveResolution U.X₁)
    (n : ℕ) (hn : 0 < n)
    (a : CohomologyClass P.cochainComplex J₃.cochainComplex (n : ℤ)) :
    balancedYonedaEquiv P I J₁ (n + 1)
        (balancedCoefficientDimensionShift hU P I J₃ J₁ n hn a) =
      (balancedYonedaEquiv P I J₃ n a).comp hU.extClass rfl := by
  dsimp only [balancedCoefficientDimensionShift, AddEquiv.trans]
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- The two orders of dimension shifting anticommute also in mixed models,
through their augmentation-based computing readers. -/
theorem balancedDimensionShifts_anticommute (hS : S.ShortExact) (hU : U.ShortExact)
    [Projective S.X₂] [Injective U.X₂]
    (P₁ : ProjectiveResolution S.X₁) (I₁ : InjectiveResolution S.X₁)
    (P₃ : ProjectiveResolution S.X₃) (I₃ : InjectiveResolution S.X₃)
    (J₃ : InjectiveResolution U.X₃) (J₁ : InjectiveResolution U.X₁)
    (n : ℕ) (hn : 0 < n)
    (a : CohomologyClass P₁.cochainComplex J₃.cochainComplex (n : ℤ)) :
    balancedCoefficientDimensionShift hU P₃ I₃ J₃ J₁ (n + 1) (by omega)
        (balancedSourceDimensionShift hS P₁ I₁ P₃ I₃ J₃ n hn a) =
      -(balancedSourceDimensionShift hS P₁ I₁ P₃ I₃ J₁ (n + 1) (by omega)
        (balancedCoefficientDimensionShift hU P₁ I₁ J₃ J₁ n hn a)) := by
  apply (balancedYonedaEquiv P₃ I₃ J₁ (n + 2)).injective
  rw [map_neg, balancedCoefficientDimensionShift_reader, balancedSourceDimensionShift_reader,
    balancedSourceDimensionShift_reader, balancedCoefficientDimensionShift_reader]
  simpa only [neg_neg] using
    (congrArg (fun x => -x)
      (δ_coefficient_anticommute hU hS (balancedYonedaEquiv P₁ I₁ J₃ n a))).symm

end DimensionShift

end CategoryTheory.Abelian.Ext
