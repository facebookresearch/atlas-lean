/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.CoEilenbergMooreBaseChange
public import Mathlib.CategoryTheory.Monad.Comonadicity

/-!
# Categories presented by comonad coalgebras

A copresentation of `U : D ⥤ C` specifies a comonad `G`, an equivalence
`D ≌ G.Coalgebra`, and a natural isomorphism from its composite with `G.forget` to `U`.
It supplies the cofree right adjoint, faithfulness, conservativity, and creation of
`U`-cosplit equalizers. Beck's comparison-functor formulation is used when the two
categories have the same morphism universe, as required by that Mathlib theorem.
Strong carrier-changing comparisons give carrier and cofree-object squares between
copresentations. No geometric or higher-categorical assumptions are used.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

open Category Limits

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- A copresentation of `U : D ⥤ C` specifies a comonad `G : Comonad C`,
an equivalence `e : D ≌ G.Coalgebra`, and a natural isomorphism `e.functor ⋙ G.forget ≅ U`.
Unlike comonadicity alone, this datum retains that particular comonad and equivalence.
The equivalence includes its inverse, unit, counit, and triangle identities. -/
structure EilenbergMooreCopresentation (U : D ⥤ C) where
  /-- The comonad on the carrier category. -/
  comonad : Comonad C
  /-- The specified equivalence with the category of coalgebras. -/
  equivalence : D ≌ comonad.Coalgebra
  /-- The forward equivalence commutes with the carrier functor. -/
  forgetIso : equivalence.functor ⋙ comonad.forget ≅ U

namespace EilenbergMooreCopresentation

variable {U : D ⥤ C}

/-- The cofree functor is `G.cofree ⋙ e.inverse`, sending `X` to the inverse image
of the cofree coalgebra `(G X, δ_X)` and `f` to the inverse image of `G(f)`. -/
def cofree (P : EilenbergMooreCopresentation U) : C ⥤ D :=
  P.comonad.cofree ⋙ P.equivalence.inverse

/-- The adjunction `U ⊣ G.cofree ⋙ e.inverse`, transported from `e.functor ⊣ e.inverse`
and `G.forget ⊣ G.cofree` along the specified carrier isomorphism. -/
def adjunction (P : EilenbergMooreCopresentation U) : U ⊣ P.cofree :=
  (P.equivalence.toAdjunction.comp P.comonad.adj).ofNatIsoLeft P.forgetIso

/-- The carrier functor of an explicit coalgebra copresentation is a left adjoint. -/
theorem isLeftAdjoint (P : EilenbergMooreCopresentation U) : U.IsLeftAdjoint :=
  P.adjunction.isLeftAdjoint

/-- The carrier functor of an explicit copresentation is faithful. -/
theorem faithful (P : EilenbergMooreCopresentation U) : U.Faithful := by
  let : P.equivalence.functor.IsEquivalence := P.equivalence.isEquivalence_functor
  exact Functor.Faithful.of_iso P.forgetIso

/-- The carrier functor of an explicit copresentation reflects isomorphisms. -/
theorem reflectsIsomorphisms (P : EilenbergMooreCopresentation U) : U.ReflectsIsomorphisms := by
  let : P.equivalence.functor.IsEquivalence := P.equivalence.isEquivalence_functor
  exact reflectsIsomorphisms_of_iso P.forgetIso

end EilenbergMooreCopresentation

namespace Functor

/-- If `α : F ≅ G` and the images of `f,g` under `G` have a split equalizer, then their
images under `F` have one. Its injection is `ι ≫ α.inv.app X`, its left retraction is
`α.hom.app X ≫ r`, and its right retraction is `α.hom.app Y ≫ s ≫ α.inv.app X`. -/
theorem isCosplitPair_of_iso {F G : D ⥤ C} (α : F ≅ G)
    {X Y : D} (f g : X ⟶ Y) [G.IsCosplitPair f g] : F.IsCosplitPair f g := by
  let ι := HasSplitEqualizer.equalizerι (G.map f) (G.map g)
  let q := HasSplitEqualizer.isSplitEqualizer (G.map f) (G.map g)
  refine ⟨_, ι ≫ α.inv.app X, ⟨?_⟩⟩
  refine
    { leftRetraction := α.hom.app X ≫ q.leftRetraction
      rightRetraction := α.hom.app Y ≫ q.rightRetraction ≫ α.inv.app X
      condition := ?_
      ι_leftRetraction := ?_
      bottom_rightRetraction := ?_
      top_rightRetraction := ?_ }
  · dsimp only [ι]
    simp only [Category.assoc]
    rw [← α.inv.naturality f, ← α.inv.naturality g]
    simp only [← Category.assoc]
    rw [q.condition]
  · dsimp only [ι]
    simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using q.ι_leftRetraction
  · simp only [← Category.assoc]
    rw [α.hom.naturality g]
    simp only [Category.assoc]
    rw [reassoc_of% q.bottom_rightRetraction]
    simp
  · dsimp only [ι]
    simp only [← Category.assoc]
    rw [α.hom.naturality f]
    simp only [Category.assoc]
    rw [reassoc_of% q.top_rightRetraction]

end Functor

namespace EilenbergMooreCopresentation

variable {U : D ⥤ C}

/-- For independently sized categories and a copresentation `P` of `U`, `U` creates
an equalizer of any `f,g` whose images under `U` have a split equalizer. -/
@[implicit_reducible]
def createsCosplitEqualizer (P : EilenbergMooreCopresentation U)
    {X Y : D} (f g : X ⟶ Y) [U.IsCosplitPair f g] :
    CreatesLimit (parallelPair f g) U := by
  letI : P.equivalence.functor.IsEquivalence := P.equivalence.isEquivalence_functor
  letI : (P.equivalence.functor ⋙ P.comonad.forget).IsCosplitPair f g :=
    Functor.isCosplitPair_of_iso P.forgetIso f g
  letI : P.comonad.forget.IsCosplitPair
      (P.equivalence.functor.map f) (P.equivalence.functor.map g) := by
    change (P.equivalence.functor ⋙ P.comonad.forget).IsCosplitPair f g
    infer_instance
  letI : CreatesLimit
      (parallelPair (P.equivalence.functor.map f) (P.equivalence.functor.map g))
      P.comonad.forget :=
    Comonad.createsFSplitEqualizersOfComonadic (F := P.comonad.forget) _ _
  letI : CreatesLimit
      (parallelPair
        ((parallelPair f g ⋙ P.equivalence.functor).map WalkingParallelPairHom.left)
        ((parallelPair f g ⋙ P.equivalence.functor).map WalkingParallelPairHom.right))
      P.comonad.forget := by
    simpa using (inferInstance : CreatesLimit
      (parallelPair (P.equivalence.functor.map f) (P.equivalence.functor.map g))
      P.comonad.forget)
  letI : CreatesLimit (parallelPair f g ⋙ P.equivalence.functor) P.comonad.forget :=
    createsLimitOfIsoDiagram P.comonad.forget
      (diagramIsoParallelPair (parallelPair f g ⋙ P.equivalence.functor)).symm
  letI : CreatesLimit (parallelPair f g) (P.equivalence.functor ⋙ P.comonad.forget) :=
    compCreatesLimit P.equivalence.functor P.comonad.forget
  exact createsLimitOfNatIso P.forgetIso

/-- A comonadic left adjoint has the copresentation given by Mathlib's comparison
equivalence `Comonad.comparison` and its carrier isomorphism `Comonad.comparisonForget`. -/
def ofComonadicLeftAdjoint (U : D ⥤ C) [ComonadicLeftAdjoint U] :
    EilenbergMooreCopresentation U where
  comonad := (comonadicAdjunction U).toComonad
  equivalence := (Comonad.comparison (comonadicAdjunction U)).asEquivalence
  forgetIso := Comonad.comparisonForget (comonadicAdjunction U)

section Beck

variable {C' : Type u₁} [Category.{v₁} C']
variable {D' : Type u₂} [Category.{v₁} D']
variable {U' : D' ⥤ C'}

/-- When both categories have morphism universe `v₁`, a copresentation supplies
Mathlib's class asserting creation of every carrier-cosplit equalizer. -/
@[implicit_reducible]
def createsCosplitEqualizers (P : EilenbergMooreCopresentation U') :
    Comonad.CreatesLimitOfIsCosplitPair U' where
  out := P.createsCosplitEqualizer

/-- With a common morphism universe, the carrier functor of a copresentation is
comonadic in Mathlib's comparison-functor sense, by Beck's creation theorem. -/
@[implicit_reducible]
def comonadicLeftAdjoint (P : EilenbergMooreCopresentation U') :
    ComonadicLeftAdjoint U' := by
  letI := P.createsCosplitEqualizers
  exact Comonad.comonadicOfCreatesFSplitEqualizers P.adjunction

/-- For categories with a common morphism universe, a left adjoint creating equalizers
of its carrier-cosplit pairs has an explicit over-carrier coalgebra copresentation. -/
def ofCreatesCosplitEqualizers {R : C' ⥤ D'} (adj : U' ⊣ R)
    [Comonad.CreatesLimitOfIsCosplitPair U'] : EilenbergMooreCopresentation U' := by
  letI : ComonadicLeftAdjoint U' := Comonad.comonadicOfCreatesFSplitEqualizers adj
  exact ofComonadicLeftAdjoint U'

end Beck

variable {A : Type u₃} [Category.{v₃} A]
variable {B : Type u₄} [Category.{v₄} B]
variable {U : A ⥤ C} {V : B ⥤ D}

/-- Given copresentations `P,Q`, carrier `F : C ⥤ D`, and structured transport `H : A ⥤ B`,
a strong base change specifies an invertible comparison between their comonads and
an isomorphism `H ⋙ Q.e ≅ P.e ⋙ lift(F)`. No geometric interpretation is assumed. -/
structure StrongBaseChange (P : EilenbergMooreCopresentation U)
    (Q : EilenbergMooreCopresentation V) (F : C ⥤ D) (H : A ⥤ B) where
  /-- The invertible comonad comparison with counit and comultiplication laws. -/
  comonadComparison : Comonad.StrongCoEMBaseChange P.comonad Q.comonad F
  /-- The natural isomorphism identifying the specified transport with coalgebra transport. -/
  liftIso : H ⋙ Q.equivalence.functor ≅ P.equivalence.functor ⋙ comonadComparison.lift

namespace StrongBaseChange

variable {P : EilenbergMooreCopresentation U} {Q : EilenbergMooreCopresentation V}
variable {F : C ⥤ D} {H : A ⥤ B}

/-- The carrier square `H ⋙ V ≅ U ⋙ F`, obtained from the two carrier identifications
and the specified coalgebra-transport square. Both directions use their specified inverses. -/
def carrierIso (R : StrongBaseChange P Q F H) : H ⋙ V ≅ U ⋙ F :=
  Functor.isoWhiskerLeft H Q.forgetIso.symm ≪≫
    (Functor.associator H Q.equivalence.functor Q.comonad.forget).symm ≪≫
    Functor.isoWhiskerRight R.liftIso Q.comonad.forget ≪≫
    Functor.associator P.equivalence.functor R.comonadComparison.lift Q.comonad.forget ≪≫
    Functor.isoWhiskerLeft P.equivalence.functor (Iso.refl _) ≪≫
    (Functor.associator P.equivalence.functor P.comonad.forget F).symm ≪≫
    Functor.isoWhiskerRight P.forgetIso F

/-- Cancelling the source and target equivalences gives
`P.e.inverse ⋙ H ≅ lift(F) ⋙ Q.e.inverse`. -/
def inverseLiftIso (R : StrongBaseChange P Q F H) :
    P.equivalence.inverse ⋙ H ≅ R.comonadComparison.lift ⋙ Q.equivalence.inverse :=
  Iso.isoCompInverse
    (Functor.associator P.equivalence.inverse H Q.equivalence.functor ≪≫
      Iso.inverseCompIso R.liftIso)

/-- The cofree-object square `P.cofree ⋙ H ≅ F ⋙ Q.cofree`, obtained from
`inverseLiftIso` and the strong comparison's cofree coalgebra isomorphism. -/
def cofreeIso (R : StrongBaseChange P Q F H) : P.cofree ⋙ H ≅ F ⋙ Q.cofree :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft P.comonad.cofree R.inverseLiftIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight R.comonadComparison.cofreeIso Q.equivalence.inverse ≪≫
    Functor.associator _ _ _

/-- The identity strong base change has identity carrier and structured functors;
its structured comparison is built from the unitors and the identity coalgebra lift. -/
def id (P : EilenbergMooreCopresentation U) : StrongBaseChange P P (𝟭 C) (𝟭 A) where
  comonadComparison := Comonad.StrongCoEMBaseChange.id P.comonad
  liftIso := Functor.leftUnitor P.equivalence.functor ≪≫
    (Functor.rightUnitor P.equivalence.functor).symm ≪≫
    Functor.isoWhiskerLeft P.equivalence.functor
      (Comonad.CoEMBaseChange.liftIdIso P.comonad).symm

/-- Compose strong base changes along `F ⋙ G` and `H ⋙ J`. The coalgebra comparison
is the composite comparison; the structured square uses `liftCompIso` and the two given squares. -/
def comp {E : Type u₅} [Category.{v₅} E] {K : Type u₆} [Category.{v₆} K]
    {W : K ⥤ E} {R : EilenbergMooreCopresentation W} {G : D ⥤ E} {J : B ⥤ K}
    (R₁ : StrongBaseChange P Q F H) (R₂ : StrongBaseChange Q R G J) :
    StrongBaseChange P R (F ⋙ G) (H ⋙ J) where
  comonadComparison := R₁.comonadComparison.comp R₂.comonadComparison
  liftIso := Functor.associator H J R.equivalence.functor ≪≫
    Functor.isoWhiskerLeft H R₂.liftIso ≪≫
    (Functor.associator H Q.equivalence.functor R₂.comonadComparison.lift).symm ≪≫
    Functor.isoWhiskerRight R₁.liftIso R₂.comonadComparison.lift ≪≫
    Functor.associator P.equivalence.functor R₁.comonadComparison.lift
      R₂.comonadComparison.lift ≪≫
    Functor.isoWhiskerLeft P.equivalence.functor
      (Comonad.CoEMBaseChange.liftCompIso
        R₁.comonadComparison.toCoEMBaseChange R₂.comonadComparison.toCoEMBaseChange).symm

end StrongBaseChange

end EilenbergMooreCopresentation

end CategoryTheory
