/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua

/-
Adapted from `SyntheticGeometry/Topos/TrivialCoverEvaluation.lean` (Apache License 2.0).
Authors: @toskua
-/
/-
Portions of the universe-polymorphic plus-construction arguments are adapted from:
`Mathlib/CategoryTheory/Sites/LocallyInjective.lean` (Mathlib):
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license. Authors: Joël Riou
`Mathlib/CategoryTheory/Sites/LocallySurjective.lean` (Mathlib):
Copyright (c) 2022 Andrew Yang. All rights reserved.
Released under Apache 2.0 license. Authors: Andrew Yang, Joël Riou
-/

module

public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Evaluation at an object with no nontrivial covers

If every covering sieve of `X` is maximal, then local bijectivity at `X` is ordinary
bijectivity.  Consequently sheafification does not change the value at `X`, and evaluation at
`X` preserves colimits of type-valued sheaves.

If the site is subcanonical, its represented sheaf at `X` is also projective: its Hom functor
preserves the self-pushout of each epimorphism, so Mathlib's epi-preservation criterion applies.
-/

@[expose] public section

universe u v w t z

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- An object of a site has trivial covers if its only covering sieve is the maximal sieve. -/
def IsCoverTrivialAt (X : C) : Prop :=
  ∀ (S : Sieve X), S ∈ J X → S = ⊤

namespace IsCoverTrivialAt

variable {J} {X : C}

/-- A locally surjective map of type-valued presheaves is surjective at an object with trivial
covers. -/
theorem app_surjective_of_isLocallySurjective
    (hX : J.IsCoverTrivialAt X)
    {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q)
    [Presheaf.IsLocallySurjective J f] :
    Function.Surjective (f.app (op X)) := by
  intro y
  have htop : Presheaf.imageSieve f y = ⊤ :=
    hX _ (Presheaf.imageSieve_mem J f y)
  have hid : Presheaf.imageSieve f y (𝟙 X) := by simp [htop]
  obtain ⟨x, hx⟩ := hid
  exact ⟨x, by simpa using hx⟩

/-- A locally injective map of type-valued presheaves is injective at an object with trivial
covers. -/
theorem app_injective_of_isLocallyInjective
    (hX : J.IsCoverTrivialAt X)
    {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q)
    [Presheaf.IsLocallyInjective J f] :
    Function.Injective (f.app (op X)) := by
  intro x y hxy
  have hmem : Presheaf.equalizerSieve (F := P) x y ∈ J X := by
    simpa using Presheaf.equalizerSieve_mem J f x y hxy
  exact (Presheaf.equalizerSieve_eq_top_iff (F := P) x y).mp (hX _ hmem)

/-! The library instances for local bijectivity of the explicit plus-plus sheafification are
stated in the smallest possible universe.  The following two proofs are universe-polymorphic
versions of the same argument, needed for large type-valued sheaves. -/

open GrothendieckTopology.Plus

theorem isLocallyInjective_toPlus_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallyInjective J (J.toPlus P) := by
  constructor
  intro X x y h
  rw [toPlus_eq_mk, toPlus_eq_mk, eq_mk_iff_exists] at h
  obtain ⟨W, h₁, h₂, eq⟩ := h
  exact J.superset_covering
    (fun Y f hf ↦ congr_fun (congr_arg Subtype.val eq) ⟨Y, f, hf⟩) W.2

theorem isLocallySurjective_toPlus_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallySurjective J (J.toPlus P) := by
  constructor
  intro X x
  obtain ⟨S, x, rfl⟩ := exists_rep x
  refine J.superset_covering (fun Y f hf => ⟨x.1 ⟨Y, f, hf⟩, ?_⟩) S.2
  rw [toPlus_eq_mk, res_mk_eq_mk_pullback, eq_mk_iff_exists]
  refine ⟨S.pullback f, homOfLE le_top, 𝟙 _, ?_⟩
  ext ⟨Z, g, hg⟩
  simpa using!
    x.2
    { fst.hf := hf, snd.hf := S.1.downward_closed hf g, r.g₁ := g, r.g₂ := 𝟙 Z, .. }

theorem isLocallyInjective_toConcreteSheafify_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallyInjective J (J.toSheafify P) := by
  dsimp [GrothendieckTopology.toSheafify]
  rw [GrothendieckTopology.plusMap_toPlus]
  let _ : Presheaf.IsLocallyInjective J (J.toPlus P) :=
    isLocallyInjective_toPlus_large (J := J) P
  let _ : Presheaf.IsLocallyInjective J (J.toPlus (J.plusObj P)) :=
    isLocallyInjective_toPlus_large (J := J) (J.plusObj P)
  exact Presheaf.isLocallyInjective_comp J (J.toPlus P) (J.toPlus (J.plusObj P))

theorem isLocallySurjective_toConcreteSheafify_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallySurjective J (J.toSheafify P) := by
  dsimp [GrothendieckTopology.toSheafify]
  rw [GrothendieckTopology.plusMap_toPlus]
  let _ : Presheaf.IsLocallySurjective J (J.toPlus P) :=
    isLocallySurjective_toPlus_large (J := J) P
  let _ : Presheaf.IsLocallySurjective J (J.toPlus (J.plusObj P)) :=
    isLocallySurjective_toPlus_large (J := J) (J.plusObj P)
  exact Presheaf.isLocallySurjective_comp J (J.toPlus P) (J.toPlus (J.plusObj P))

variable [HasWeakSheafify J (Type (max u v z))]

/-- The abstract sheafification unit is locally surjective in every larger coefficient
universe.  Mathlib's default instance only covers the smallest universe of the site; the
explicit plus-plus comparison transfers the universe-polymorphic result above to the chosen
left adjoint. -/
theorem isLocallySurjective_toAbstractSheafify_large
    (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P) := by
  rw [← toSheafify_plusPlusIsoSheafify_hom
    (J := J) (D := Type (max u v z)) P]
  let _ : Presheaf.IsLocallySurjective J (J.toSheafify P) :=
    isLocallySurjective_toConcreteSheafify_large (J := J) P
  infer_instance

/-- Sheafification is pointwise bijective at an object with trivial covers. -/
theorem toSheafify_app_bijective
    (hX : J.IsCoverTrivialAt X) (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Function.Bijective ((CategoryTheory.toSheafify J P).app (op X)) := by
  let _ : Presheaf.IsLocallyInjective J (J.toSheafify P) :=
    isLocallyInjective_toConcreteSheafify_large (J := J) P
  let _ : Presheaf.IsLocallySurjective J (J.toSheafify P) :=
    isLocallySurjective_toConcreteSheafify_large (J := J) P
  have hConcrete : Function.Bijective ((J.toSheafify P).app (op X)) :=
    ⟨hX.app_injective_of_isLocallyInjective (J.toSheafify P),
      hX.app_surjective_of_isLocallySurjective (J.toSheafify P)⟩
  have hIso : Function.Bijective
      ((plusPlusIsoSheafify J (Type (max u v z)) P).hom.app (op X)) := by
    rw [← isIso_iff_bijective]
    infer_instance
  have hcomp := hIso.comp hConcrete
  have happ := congr_app
    (toSheafify_plusPlusIsoSheafify_hom (J := J) (D := Type (max u v z)) P) (op X)
  rw [← happ]
  simpa only [NatTrans.comp_app, types_comp] using hcomp

/-- Evaluation of the sheafification unit is an actual equivalence at an object
with trivial covers. Its inverse recovers the original presheaf section. -/
noncomputable def sheafifySectionEquiv
    (hX : J.IsCoverTrivialAt X) (P : Cᵒᵖ ⥤ Type (max u v z)) :
    P.obj (op X) ≃ (CategoryTheory.sheafify J P).obj (op X) :=
  Equiv.ofBijective ((CategoryTheory.toSheafify J P).app (op X))
    (hX.toSheafify_app_bijective P)

/-- The section equivalence commutes with every morphism of presheaves. -/
theorem sheafifySectionEquiv_naturality
    (hX : J.IsCoverTrivialAt X)
    {P Q : Cᵒᵖ ⥤ Type (max u v z)} (f : P ⟶ Q) (x : P.obj (op X)) :
    hX.sheafifySectionEquiv Q (f.app (op X) x) =
      (CategoryTheory.sheafifyMap J f).app (op X) (hX.sheafifySectionEquiv P x) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (CategoryTheory.toSheafify_naturality J f) (op X)) x

/-- The inverse section equivalence is natural as well. -/
theorem sheafifySectionEquiv_symm_naturality
    (hX : J.IsCoverTrivialAt X)
    {P Q : Cᵒᵖ ⥤ Type (max u v z)} (f : P ⟶ Q)
    (x : (CategoryTheory.sheafify J P).obj (op X)) :
    (hX.sheafifySectionEquiv Q).symm ((CategoryTheory.sheafifyMap J f).app (op X) x) =
      f.app (op X) ((hX.sheafifySectionEquiv P).symm x) := by
  apply (hX.sheafifySectionEquiv Q).injective
  rw [Equiv.apply_symm_apply, sheafifySectionEquiv_naturality, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of type-valued sheaves at an object with trivial covers preserves any specified
colimit.  The proof compares the pointwise presheaf colimit with its sheafification; their values
at `X` are isomorphic because the sheafification unit is locally bijective and all covers of `X`
are maximal. -/
theorem preservesColimit_sheafSections
    (hX : J.IsCoverTrivialAt X)
    {K : Type w} [Category.{t} K]
    (F : K ⥤ Sheaf J (Type (max u v z)))
    [HasColimitsOfShape K (Type (max u v z))] :
    PreservesColimit F ((sheafSections J (Type (max u v z))).obj (op X)) := by
  let E : Cocone (F ⋙ sheafToPresheaf J (Type (max u v z))) :=
    colimit.cocone _
  let hE : IsColimit E := colimit.isColimit _
  apply preservesColimit_of_preserves_colimit_cocone
    (Sheaf.isColimitSheafifyCocone E hE)
  let hEX : IsColimit
      (((evaluation Cᵒᵖ (Type (max u v z))).obj (op X)).mapCocone E) :=
    isColimitOfPreserves ((evaluation Cᵒᵖ (Type (max u v z))).obj (op X)) hE
  let e : E.pt.obj (op X) ≅ (CategoryTheory.sheafify J E.pt).obj (op X) :=
    (hX.sheafifySectionEquiv E.pt).toIso
  apply IsColimit.ofIsoColimit hEX
  refine Cocone.ext e (fun k ↦ ?_)
  simp only [Functor.mapCocone_ι_app]
  change (E.ι.app k).app (op X) ≫ (CategoryTheory.toSheafify J E.pt).app (op X) =
    ((Sheaf.sheafifyCocone E).ι.app k).hom.app (op X)
  have hι := congrArg (fun q ↦ q.app (op X)) (Sheaf.sheafifyCocone_ι_app_val E k)
  simpa only [NatTrans.comp_app] using hι.symm

/-- A represented sheaf is compact at a trivial-cover object.  This is the Yoneda form of
`preservesColimit_sheafSections`, including the universe lift built into `uliftYoneda`. -/
theorem preservesColimit_uliftYoneda_coyoneda
    (hX : J.IsCoverTrivialAt X)
    [J.Subcanonical]
    {K : Type w} [Category.{t} K]
    (F : K ⥤ Sheaf J (Type (max u v z)))
    [HasColimitsOfShape K (Type (max u v z))] :
    PreservesColimit F
      (coyoneda.obj (op ((uliftYoneda.{max u z} J).obj X))) := by
  let evalX := (sheafSections J (Type (max u v z))).obj (op X)
  let _ : PreservesColimit F evalX := hX.preservesColimit_sheafSections F
  let _ : PreservesColimit F (evalX ⋙ uliftFunctor.{u}) := inferInstance
  let rhs :=
    (evaluation Cᵒᵖ (Type (max u v z)) ⋙
      (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u} ⋙
      (Functor.whiskeringLeft _ _ _).obj
        (sheafToPresheaf J (Type (max u v z)))).obj (op X)
  let _ : PreservesColimit F rhs := by
    change PreservesColimit F (evalX ⋙ uliftFunctor.{u})
    infer_instance
  exact preservesColimit_of_natIso F
    (J.uliftYonedaOpCompCoyoneda.app (op X)).symm

/-- A represented sheaf at an object with trivial covers is projective. -/
theorem projective_uliftYoneda
    (hX : J.IsCoverTrivialAt X)
    [J.Subcanonical] :
    Projective ((J.uliftYoneda.{max u z}).obj X) := by
  rw [Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
  constructor
  intro A B e he
  let _ : PreservesColimit (span e e)
      (coyoneda.obj (op ((J.uliftYoneda.{max u z}).obj X))) :=
    hX.preservesColimit_uliftYoneda_coyoneda (span e e)
  exact preserves_epi_of_preservesColimit
    (coyoneda.obj (op ((J.uliftYoneda.{max u z}).obj X))) e

end IsCoverTrivialAt

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Coverage

variable {C : Type u} [Category.{v} C]

/-- If every generating cover at an object generates the maximal sieve, then that object has no
nontrivial covers in the topology generated by the coverage. -/
theorem toGrothendieck_isCoverTrivialAt_of_generate_eq_top
    (K : Coverage C) (X : C)
    (hK : ∀ (R : Presieve X), R ∈ K X → Sieve.generate R = ⊤) :
    K.toGrothendieck.IsCoverTrivialAt X := by
  intro S hS
  change Coverage.Saturate K X S at hS
  have aux : ∀ {Y : C} {T : Sieve Y},
      Coverage.Saturate K Y T → Y = X → T = ⊤ := by
    intro Y T hT
    induction hT with
    | of Y R hR =>
        intro hYX
        subst Y
        exact hK R hR
    | top Y =>
        intro _
        rfl
    | transitive Y R T hR hlocal ihR ihlocal =>
        intro hYX
        have hRtop : R = ⊤ := ihR hYX
        have hid : R (𝟙 Y) := by simp [hRtop]
        have hpull : T.pullback (𝟙 Y) = ⊤ := ihlocal hid hYX
        simpa using hpull
  exact aux hS rfl

end CategoryTheory.Coverage
