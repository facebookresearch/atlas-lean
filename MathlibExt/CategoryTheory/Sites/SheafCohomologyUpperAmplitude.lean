/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.SheafCohomologyRightDerived
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FiniteCohomologicalDimensionTail
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FunctorialInjectiveSingle

/-!
# Upper amplitude of derived global sections

A uniform vanishing bound for sheaf cohomology gives the ordinary
right-derived bound for global sections through the integral-generator
comparison. With functorial injective replacements of integer complexes,
the unbounded derived-functor construction then gives upper
amplitude `b+d` on objects with cohomology at most `b`.

The replacement functor and its natural quasi-isomorphism are explicit
mathematical data. The cohomological bound is also explicit. These data
are not inferred from the existence of enough injectives or from the
choice of a site. No lower bound on the input object is required once
the stated replacement data are provided.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w wSh wAb

namespace CategoryTheory.Sheaf

variable {S : Type u} [Category.{v} S] (J : GrothendieckTopology S)
  [HasSheafify J AddCommGrpCat.{w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]





variable [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{w})] [HasExt.{max u w} (Sheaf J
  AddCommGrpCat.{w})] [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory.{wSh} (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory.{wAb}
    AddCommGrpCat.{w}]

variable (d : ℕ)
  (hH : FunctorFamily.VanishesAbove
    (fun n => (Sheaf.functorH J n : (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w})) d)
  (ρ : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ ⥤ CochainComplex (InjectiveObject (Sheaf J
    AddCommGrpCat.{w})) ℤ)
  (ι : 𝟭 (CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) ⟶
    ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι (Sheaf J AddCommGrpCat.{w})) (.up ℤ)))
  (hι : ∀ K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ, QuasiIso (ι.app K))

include d hH in
/-- On the bounded-below derived category, enough injectives supply the
model. The sheaf-cohomology bound gives upper amplitude without a
functorial replacement of all unbounded complexes. -/
theorem gamma_isLE_rightDerivedFunctorPlus_of_cohomology_vanishing
    [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] (K : DerivedCategory.Plus (Sheaf J
      AddCommGrpCat.{w})) (b : ℤ) (hK : K.IsLE b) :
    ((Sheaf.Γ J AddCommGrpCat.{w}).rightDerivedFunctorPlus.obj K).IsLE (b + (d : ℤ)) :=
  (Sheaf.Γ J AddCommGrpCat.{w}).isLE_rightDerivedFunctorPlus d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) K b hK

section GivenRightDerived

variable (RG : DerivedCategory (Sheaf J AddCommGrpCat.{w}) ⥤ DerivedCategory AddCommGrpCat.{w})
  (ε : (Functor.mapHomologicalComplex (Sheaf.Γ J AddCommGrpCat.{w}) (.up ℤ) ⋙ DerivedCategory.Q) ⟶
    DerivedCategory.Q ⋙ RG)
  [RG.IsRightDerivedFunctor ε (HomologicalComplex.quasiIso (Sheaf J AddCommGrpCat.{w}) (.up ℤ))]

include d hH ρ ι hι ε in
/-- A supplied injective resolution compares cohomology of the actual derived
global sections of a single coefficient with its sheaf cohomology. -/
def gammaRightDerivedSingleIsoOfResolution
    {Q : (Sheaf J AddCommGrpCat.{w})} (I : InjectiveResolution Q) (n : ℕ) :
    (AddCommGrpCat.uliftFunctor.{u, w}).obj ((DerivedCategory.homologyFunctor AddCommGrpCat.{w} (n
      : ℤ)).obj
      (RG.obj ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj Q))) ≅
        (Sheaf.functorH.{max u w} J n :
          (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w}).obj Q :=
  (AddCommGrpCat.uliftFunctor.{u, w}).mapIso ((Sheaf.Γ J
    AddCommGrpCat.{w}).rightDerivedSingleIsoOfResolution d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) ρ ι hι RG ε I n) ≪≫
      (gammaRightDerivedIsoSheafCohomology J n).app Q

include d hH ρ ι hι ε in
/-- The single-coefficient comparison preserves the original sheaf map and its
actual injective-resolution lift. -/
theorem gammaRightDerivedSingleIsoOfResolution_naturality
    {Q Q' : (Sheaf J AddCommGrpCat.{w})} (I : InjectiveResolution Q) (I' : InjectiveResolution Q')
    (f : Q ⟶ Q') (φ : I.Hom I' f) (n : ℕ) :
    (AddCommGrpCat.uliftFunctor.{u, w}).map ((DerivedCategory.homologyFunctor AddCommGrpCat.{w} (n
      : ℤ)).map
        (RG.map ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map f))) ≫
        (gammaRightDerivedSingleIsoOfResolution J d hH ρ ι hι RG ε I' n).hom =
      (gammaRightDerivedSingleIsoOfResolution J d hH ρ ι hι RG ε I n).hom ≫
        (Sheaf.functorH.{max u w} J n :
          (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w}).map f := by
  let a := (Sheaf.Γ J AddCommGrpCat.{w}).rightDerivedSingleIsoOfResolution d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) ρ ι hι RG ε I n
  let a' := (Sheaf.Γ J AddCommGrpCat.{w}).rightDerivedSingleIsoOfResolution d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) ρ ι hι RG ε I' n
  have h0 := (Sheaf.Γ J AddCommGrpCat.{w}).rightDerivedSingleIsoOfResolution_naturality d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) ρ ι hι RG ε I I' f φ n
  have hL := congrArg (AddCommGrpCat.uliftFunctor.{u, w}).map h0
  simp only [Functor.map_comp] at hL
  change (AddCommGrpCat.uliftFunctor.{u, w}).map ((DerivedCategory.homologyFunctor
    AddCommGrpCat.{w} (n : ℤ)).map
      (RG.map ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map f))) ≫
      ((AddCommGrpCat.uliftFunctor.{u, w}).map a'.hom ≫ (gammaRightDerivedIsoSheafCohomology J
        n).hom.app Q') =
    ((AddCommGrpCat.uliftFunctor.{u, w}).map a.hom ≫ (gammaRightDerivedIsoSheafCohomology J
      n).hom.app Q) ≫
      (Sheaf.functorH.{max u w} J n : (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w}).map f
  calc
    _ = ((AddCommGrpCat.uliftFunctor.{u, w}).map a.hom ≫ (AddCommGrpCat.uliftFunctor.{u, w}).map
      (((Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n).map f)) ≫
        (gammaRightDerivedIsoSheafCohomology J n).hom.app Q' := by
      rw [← Category.assoc, hL]
    _ = (AddCommGrpCat.uliftFunctor.{u, w}).map a.hom ≫ (gammaRightDerivedIsoSheafCohomology J
      n).hom.app Q ≫
        (Sheaf.functorH.{max u w} J n :
          (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w}).map f := by
      simpa only [Category.assoc] using congrArg (fun b => (AddCommGrpCat.uliftFunctor.{u, w}).map
        a.hom ≫ b)
        (gammaRightDerivedIsoSheafCohomology_naturality J f n)
    _ = _ := by simp only [Category.assoc]

include d hH ρ ι hι ε in
/-- The cohomology of actual derived global sections on single coefficients
is naturally the sheaf-cohomology functor, with coefficient universes retained. -/
def gammaRightDerivedSingleIso (n : ℕ) :
    (DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0 ⋙ RG ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{w} (n : ℤ)) ⋙
          (AddCommGrpCat.uliftFunctor.{u, w}) ≅
      (Sheaf.functorH.{max u w} J n : (Sheaf J AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{max u w}) :=
  NatIso.ofComponents
    (fun Q => gammaRightDerivedSingleIsoOfResolution J d hH ρ ι hι RG ε
      (injectiveResolution Q) n)
    (fun {Q Q'} f => gammaRightDerivedSingleIsoOfResolution_naturality J d hH ρ ι hι RG ε
      (injectiveResolution Q) (injectiveResolution Q') f
      (InjectiveResolution.descHom f (injectiveResolution Q) (injectiveResolution Q')) n)

include d hH ρ ι hι ε in
/-- The geometric sheaf-cohomology bound transfers to upper amplitude of derived global sections. -/
theorem gamma_isLE_rightDerived_of_cohomology_vanishing
    (K : DerivedCategory (Sheaf J AddCommGrpCat.{w})) (b : ℤ) (hK : K.IsLE b) :
    (RG.obj K).IsLE (b + (d : ℤ)) :=
  (Sheaf.Γ J AddCommGrpCat.{w}).isLE_rightDerived_of_functorialInjectiveResolutions d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) ρ ι hι RG ε K b hK

include d hH ρ ι hι ε in
/-- For an arbitrary derived object `A`, a sheaf-cohomology bound at most three
kills degrees three and four of derived global sections of `τ≤−1(A[2])`. -/
theorem gamma_three_four_truncLE_shift_two
    (A : DerivedCategory (Sheaf J AddCommGrpCat.{w})) (hd : d ≤ 3) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{w} 3).obj
      (RG.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) ∧
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{w} 4).obj
      (RG.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  (Sheaf.Γ J AddCommGrpCat.{w}).isZero_homology_three_and_four_rightDerived_truncLE_shift_two d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) ρ ι hι RG ε A hd

include d hH ρ ι hι ε in
/-- A sheaf-cohomology bound at most four kills degree four of derived
global sections of `τ≤−1(A[2])`; degree three can be the upper endpoint. -/
theorem gamma_four_truncLE_shift_two
    (A : DerivedCategory (Sheaf J AddCommGrpCat.{w})) (hd : d ≤ 4) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{w} 4).obj
      (RG.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  (Sheaf.Γ J AddCommGrpCat.{w}).isZero_homology_four_rightDerived_truncLE_shift_two d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) ρ ι hι RG ε A hd

end GivenRightDerived

include d hH ρ ι hι in
/-- The native total right-derived global-sections functor constructed from
the replacement data has upper amplitude `b+d`. No derived functor is supplied as an input. -/
theorem gamma_isLE_totalRightDerived_of_cohomology_vanishing
    (K : DerivedCategory (Sheaf J AddCommGrpCat.{w})) (b : ℤ) (hK : K.IsLE b) :
    let hG := (gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH
    letI := (Sheaf.Γ J AddCommGrpCat.{w}).hasRightDerivedFunctor_of_functorialInjectiveResolutions
      d hG ρ ι hι
    (((Functor.mapHomologicalComplex (Sheaf.Γ J AddCommGrpCat.{w}) (.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerived
      DerivedCategory.Q (HomologicalComplex.quasiIso (Sheaf J AddCommGrpCat.{w}) (.up ℤ))).obj
        K).IsLE (b + (d : ℤ)) := by
  dsimp only
  exact (Sheaf.Γ J AddCommGrpCat.{w}).isLE_totalRightDerived_of_functorialInjectiveResolutions d
    ((gammaVanishesAbove_iff_smallSheafCohomology J d).mpr hH) ρ ι hι K b hK

end CategoryTheory.Sheaf
