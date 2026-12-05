/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.Limits
public import MathlibExt.CategoryTheory.Sites.SheafificationUnit
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Evaluation at an object with no nontrivial covers

If every covering sieve of `X` is maximal, local bijectivity at `X` is ordinary
bijectivity. With weak sheafification for `Type (max u v z)`, the chosen unit
therefore induces an equivalence on the value at `X`. Evaluation preserves a
specified diagram's colimit when that diagram shape has colimits in the value category.

If the site is also subcanonical, the represented sheaf at `X` is projective.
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

variable [HasWeakSheafify J (Type (max u v z))]

/-- With `HasWeakSheafify J (Type (max u v z))`, the chosen sheafification unit
is pointwise bijective at any object whose only `J`-covering sieve is maximal. -/
theorem toSheafify_app_bijective
    (hX : J.IsCoverTrivialAt X) (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Function.Bijective ((CategoryTheory.toSheafify J P).app (op X)) := by
  let _ : Presheaf.IsLocallyInjective J (J.toSheafify P) :=
    Presheaf.isLocallyInjective_toConcreteSheafify_large (J := J) P
  let _ : Presheaf.IsLocallySurjective J (J.toSheafify P) :=
    Presheaf.isLocallySurjective_toConcreteSheafify_large (J := J) P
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

/-- With `HasWeakSheafify J (Type (max u v z))`, at an object `X` with trivial
covers, the actual unit gives an equivalence
`P.obj (op X) ≃ (sheafify J P).obj (op X)` whose forward map is
`(toSheafify J P).app (op X)`. -/
noncomputable def sheafifySectionEquiv
    (hX : J.IsCoverTrivialAt X) (P : Cᵒᵖ ⥤ Type (max u v z)) :
    P.obj (op X) ≃ (CategoryTheory.sheafify J P).obj (op X) :=
  Equiv.ofBijective ((CategoryTheory.toSheafify J P).app (op X))
    (hX.toSheafify_app_bijective P)

/-- For every presheaf map `f : P ⟶ Q`, the section equivalence at a trivial-cover
object sends `f.app (op X) x` to `(sheafifyMap J f).app (op X)` applied to the
image of `x`. -/
theorem sheafifySectionEquiv_naturality
    (hX : J.IsCoverTrivialAt X)
    {P Q : Cᵒᵖ ⥤ Type (max u v z)} (f : P ⟶ Q) (x : P.obj (op X)) :
    hX.sheafifySectionEquiv Q (f.app (op X) x) =
      (CategoryTheory.sheafifyMap J f).app (op X) (hX.sheafifySectionEquiv P x) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (CategoryTheory.toSheafify_naturality J f) (op X)) x

/-- For every presheaf map `f : P ⟶ Q`, the inverse section equivalence at a
trivial-cover object sends `(sheafifyMap J f).app (op X) x` to `f.app (op X)`
applied to the inverse image of `x`. -/
theorem sheafifySectionEquiv_symm_naturality
    (hX : J.IsCoverTrivialAt X)
    {P Q : Cᵒᵖ ⥤ Type (max u v z)} (f : P ⟶ Q)
    (x : (CategoryTheory.sheafify J P).obj (op X)) :
    (hX.sheafifySectionEquiv Q).symm ((CategoryTheory.sheafifyMap J f).app (op X) x) =
      f.app (op X) ((hX.sheafifySectionEquiv P).symm x) := by
  apply (hX.sheafifySectionEquiv Q).injective
  rw [Equiv.apply_symm_apply, sheafifySectionEquiv_naturality, Equiv.apply_symm_apply]

#adaptation_note
/-- The evaluated cocone legs contain definitionally equal types involving the
chosen colimit cocone and sheafification. Backward elaboration needs their
semireducible unfoldings for this comparison; the setting is declaration-local. -/
set_option backward.isDefEq.respectTransparency false in
/-- With `HasWeakSheafify J (Type (max u v z))`, evaluation at a trivial-cover
object preserves the colimit of `F : K ⥤ Sheaf J (Type (max u v z))` whenever
`Type (max u v z)` has colimits of shape `K`. No subcanonicity is required. -/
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

/-- On a subcanonical site with weak sheafification for `Type (max u v z)`,
Hom out of the represented sheaf at a trivial-cover object preserves the
colimit of `F` when the value category has colimits of its shape `K`.
This includes the universe lift in the sheaf Yoneda equivalence. -/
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

/-- On a subcanonical site with weak sheafification for `Type (max u v z)`,
the represented sheaf at a trivial-cover object is projective. -/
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
