/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import MathlibExt.CategoryTheory.Adjunction.ComonadComparison
public import MathlibExt.CategoryTheory.Adjunction.DependentBeckChevalley
public import MathlibExt.CategoryTheory.Adjunction.TripleComonad
public import MathlibExt.CategoryTheory.Comma.Over.MonoEpi

/-!
# Disk and jet functors of a morphism with chosen pullbacks

Let `η : A ⟶ B` be a morphism of an arbitrary category `C` with a chosen pullback functor
`ChosenPullbacksAlong.pullback η : Over B ⥤ Over A` and, where stated, a pushforward
`ExponentiableMorphism.pushforward η : Over A ⥤ Over B` right adjoint to it. Together with
`Over.map η` they form the adjoint triple `DiskJet.triple η`.

* `DiskJet.diskBundle η = Over.map η ⋙ pullback η` and
  `DiskJet.jetBundle η = pushforward η ⋙ pullback η` are endofunctors of `Over A`, and
  `DiskJet.diskJetAdjunction η : diskBundle η ⊣ jetBundle η` composes the two adjunctions.
* `DiskJet.jetComonad η` is the comonad of `pullback η ⊣ pushforward η`, with functor
  `jetBundle η`. Under the conjugate correspondence between `diskJetAdjunction η` and
  `𝟭 ⊣ 𝟭`, the unit `𝟭 ⟶ diskBundle η` of `Over.map η ⊣ pullback η` corresponds to the counit
  of `pullback η ⊣ pushforward η`, which is the counit of `jetComonad η`.
* For a monomorphism `η`, `diskBundle η ≅ 𝟭` (inverse of the unit of `Over.map η ⊣ pullback η`)
  and `jetBundle η ≅ 𝟭` (the counit of `pullback η ⊣ pushforward η`).
* `jetBundle η` preserves all limits, the coalgebras of `jetComonad η` have every limit shape
  of `Over A`, and the comparison functor of `pullback η ⊣ pushforward η` is an equivalence when
  `pullback η` is faithful and `Over B` is balanced with equalizers.
* For a pullback square `IsPullback i η' η g`, with Mathlib's limit-chosen pullbacks along `i`
  and `g`, there are base-change isomorphisms
  `diskBundle η ⋙ Over.pullback i ≅ Over.pullback i ⋙ diskBundle η'` and
  `jetBundle η ⋙ Over.pullback i ≅ Over.pullback i ⋙ jetBundle η'`. The forward map of the
  second is `Adjunction.comonadComparison` of the square
  `Over.pullback g ⋙ pullback η' ≅ pullback η ⋙ Over.pullback i`, so it respects the counits and
  comultiplications of `jetComonad η` and `jetComonad η'`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C]

/-- For `f : X ⟶ Y` with limit-chosen pullbacks along `f`, the isomorphism
`(Over.pullback f).obj (Over.mk (𝟙 Y)) ≅ Over.mk (𝟙 X)` whose underlying forward morphism is
the second projection `pullback.snd (𝟙 Y) f`. -/
def pullbackObjMkIdIso {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] :
    (Over.pullback f).obj (Over.mk (𝟙 Y)) ≅ Over.mk (𝟙 X) :=
  have : IsIso (pullback.snd (𝟙 Y) f) := pullback_snd_iso_of_left_iso (𝟙 Y) f
  Over.isoMk (asIso (pullback.snd (𝟙 Y) f)) (by simp)

/-- The underlying forward morphism of `Over.pullbackObjMkIdIso f` is `pullback.snd (𝟙 Y) f`. -/
@[simp]
theorem pullbackObjMkIdIso_hom_left {X Y : C} (f : X ⟶ Y) [HasPullbacksAlong f] :
    (pullbackObjMkIdIso f).hom.left = pullback.snd (𝟙 Y) f :=
  rfl

end CategoryTheory.Over

namespace CategoryTheory.DiskJet

universe w w' v u

variable {C : Type u} [Category.{v} C] {A B : C} (η : A ⟶ B)

section Disk

variable [ChosenPullbacksAlong η]

/-- For `η : A ⟶ B` with a chosen pullback functor, the endofunctor
`Over.map η ⋙ ChosenPullbacksAlong.pullback η` of `Over A`: it sends `S` to the chosen pullback
of `S.hom ≫ η` along `η`, over `A` by its second projection. -/
abbrev diskBundle : Over A ⥤ Over A :=
  Over.map η ⋙ ChosenPullbacksAlong.pullback η

/-- For a monomorphism `η : A ⟶ B`, the isomorphism `diskBundle η ≅ 𝟭 (Over A)` whose inverse
is the unit `(ChosenPullbacksAlong.mapPullbackAdj η).unit : 𝟭 (Over A) ⟶ diskBundle η` of
`Over.map η ⊣ ChosenPullbacksAlong.pullback η`. -/
def diskBundleIsoId [Mono η] : diskBundle η ≅ 𝟭 (Over A) :=
  (asIso (ChosenPullbacksAlong.mapPullbackAdj η).unit).symm

end Disk

section Jet

variable [ChosenPullbacksAlong η] [ExponentiableMorphism η]

/-- The adjoint triple `Over.map η ⊣ ChosenPullbacksAlong.pullback η ⊣
ExponentiableMorphism.pushforward η`, with adjunctions `ChosenPullbacksAlong.mapPullbackAdj η`
and `ExponentiableMorphism.pullbackPushforwardAdj η`. -/
def triple : Adjunction.Triple (Over.map η) (ChosenPullbacksAlong.pullback η)
    (ExponentiableMorphism.pushforward η) where
  adj₁ := ChosenPullbacksAlong.mapPullbackAdj η
  adj₂ := ExponentiableMorphism.pullbackPushforwardAdj η

/-- For `η : A ⟶ B` with a chosen pullback functor and a pushforward, the endofunctor
`ExponentiableMorphism.pushforward η ⋙ ChosenPullbacksAlong.pullback η` of `Over A`. -/
abbrev jetBundle : Over A ⥤ Over A :=
  ExponentiableMorphism.pushforward η ⋙ ChosenPullbacksAlong.pullback η

/-- The adjunction `diskBundle η ⊣ jetBundle η`, the composite
`(ChosenPullbacksAlong.mapPullbackAdj η).comp (ExponentiableMorphism.pullbackPushforwardAdj η)`
of `Over.map η ⊣ pullback η` and `pullback η ⊣ pushforward η`. -/
def diskJetAdjunction : diskBundle η ⊣ jetBundle η :=
  (ChosenPullbacksAlong.mapPullbackAdj η).comp (ExponentiableMorphism.pullbackPushforwardAdj η)

/-- The comonad `(ExponentiableMorphism.pullbackPushforwardAdj η).toComonad` on `Over A`. Its
functor is `jetBundle η`, its counit is the counit of `pullback η ⊣ pushforward η`, and its
comultiplication at `E` is `pullback η` applied to the unit of that adjunction at
`pushforward η E`. -/
abbrev jetComonad : Comonad (Over A) :=
  (ExponentiableMorphism.pullbackPushforwardAdj η).toComonad

/-- Under the conjugate correspondence between `diskJetAdjunction η : diskBundle η ⊣ jetBundle η`
and `Adjunction.id : 𝟭 (Over A) ⊣ 𝟭 (Over A)`, the unit
`(ChosenPullbacksAlong.mapPullbackAdj η).unit : 𝟭 (Over A) ⟶ diskBundle η` corresponds to the
counit `(ExponentiableMorphism.pullbackPushforwardAdj η).counit : jetBundle η ⟶ 𝟭 (Over A)`,
which is the counit `(jetComonad η).ε`. -/
theorem conjugateEquiv_unit_eq_counit :
    conjugateEquiv (diskJetAdjunction η) Adjunction.id
        (ChosenPullbacksAlong.mapPullbackAdj η).unit =
      (ExponentiableMorphism.pullbackPushforwardAdj η).counit :=
  (triple η).conjugateEquiv_unit_eq_counit

/-- For a monomorphism `η`, the counit
`(ExponentiableMorphism.pullbackPushforwardAdj η).counit : jetBundle η ⟶ 𝟭 (Over A)` of
`pullback η ⊣ pushforward η`, which is the counit of `jetComonad η`, is an isomorphism. -/
instance isIso_counit_of_mono [Mono η] :
    IsIso (ExponentiableMorphism.pullbackPushforwardAdj η).counit :=
  (triple η).isIso_unit_iff_isIso_counit.mp
    (inferInstanceAs (IsIso (ChosenPullbacksAlong.mapPullbackAdj η).unit))

/-- For a monomorphism `η`, the isomorphism `jetBundle η ≅ 𝟭 (Over A)` given by the counit
`(ExponentiableMorphism.pullbackPushforwardAdj η).counit`, which is `(jetComonad η).ε`. -/
def jetBundleIsoId [Mono η] : jetBundle η ≅ 𝟭 (Over A) :=
  asIso (ExponentiableMorphism.pullbackPushforwardAdj η).counit

/-- The functor `jetBundle η` preserves limits of every size. -/
instance preservesLimitsOfSize_jetBundle : PreservesLimitsOfSize.{w', w} (jetBundle η) :=
  (diskJetAdjunction η).rightAdjoint_preservesLimits

/-- The functor `(jetComonad η : Over A ⥤ Over A)` of the comonad `jetComonad η` preserves limits
of every size. -/
instance preservesLimitsOfSize_jetComonad :
    PreservesLimitsOfSize.{w', w} (jetComonad η : Over A ⥤ Over A) :=
  (triple η).preservesLimitsOfSize_comonad

/-- For a shape `J : Type w` with `Category.{w'} J`, if `Over A` has limits of shape `J`, so does
the category `(jetComonad η).Coalgebra` of Eilenberg–Moore coalgebras of `jetComonad η`. -/
instance hasLimitsOfShape_coalgebra {J : Type w} [Category.{w'} J] [HasLimitsOfShape J (Over A)] :
    HasLimitsOfShape J (jetComonad η).Coalgebra :=
  (triple η).hasLimitsOfShape_coalgebra J

/-- If `Over A` has finite limits, so does the category `(jetComonad η).Coalgebra` of
Eilenberg–Moore coalgebras of `jetComonad η`. -/
instance hasFiniteLimits_coalgebra [HasFiniteLimits (Over A)] :
    HasFiniteLimits (jetComonad η).Coalgebra :=
  ⟨fun _ _ _ => inferInstance⟩

/-- If `ChosenPullbacksAlong.pullback η : Over B ⥤ Over A` is faithful and `Over B` is balanced
and has equalizers, then the comparison functor
`Comonad.comparison (ExponentiableMorphism.pullbackPushforwardAdj η) :
Over B ⥤ (jetComonad η).Coalgebra` is an equivalence. -/
theorem isEquivalence_comonadComparison [Balanced (Over B)] [HasEqualizers (Over B)]
    [(ChosenPullbacksAlong.pullback η).Faithful] :
    (Comonad.comparison (ExponentiableMorphism.pullbackPushforwardAdj η)).IsEquivalence := by
  have : Comonad.HasEqualizerOfIsCosplitPair (ChosenPullbacksAlong.pullback η) :=
    ⟨fun _ _ _ => inferInstance⟩
  exact (triple η).isEquivalence_comonadComparison

end Jet


/-! ## Base change along pullback squares -/

section BaseChange

variable {η} {A' B' : C} {i : A' ⟶ A} {η' : A' ⟶ B'} {g : B' ⟶ B}
variable [HasPullbacksAlong i] [HasPullbacksAlong g]
variable [ChosenPullbacksAlong η] [ChosenPullbacksAlong η']

/-- For a pullback square `h : IsPullback i η' η g`, the isomorphism
`diskBundle η ⋙ Over.pullback i ≅ Over.pullback i ⋙ diskBundle η'`. It whiskers
`DependentBeckChevalley.chosenPullbackSquare h.toCommSq` by `Over.map η` and
`DependentBeckChevalley.leftBC h.flip : Over.map η ⋙ Over.pullback g ≅ Over.pullback i ⋙
Over.map η'` by `ChosenPullbacksAlong.pullback η'`; the pullbacks along `i` and `g` are
Mathlib's limit-chosen ones. -/
def diskBundleBaseChange (h : IsPullback i η' η g) :
    diskBundle η ⋙ Over.pullback i ≅ Over.pullback i ⋙ diskBundle η' :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Over.map η)
      (DependentBeckChevalley.chosenPullbackSquare h.toCommSq) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DependentBeckChevalley.leftBC h.flip)
      (ChosenPullbacksAlong.pullback η') ≪≫
    Functor.associator _ _ _

/-- For a pullback square `h : IsPullback i η' η g`, the isomorphism
`(Over.pullback i).obj ((diskBundle η).obj (Over.mk (𝟙 A))) ≅
(diskBundle η').obj (Over.mk (𝟙 A'))`: the component of `diskBundleBaseChange h` at
`Over.mk (𝟙 A)`, followed by `diskBundle η'` applied to
`Over.pullbackObjMkIdIso i : (Over.pullback i).obj (Over.mk (𝟙 A)) ≅ Over.mk (𝟙 A')`. -/
def diskBundleIdentityBaseChange (h : IsPullback i η' η g) :
    (Over.pullback i).obj ((diskBundle η).obj (Over.mk (𝟙 A))) ≅
      (diskBundle η').obj (Over.mk (𝟙 A')) :=
  (diskBundleBaseChange h).app (Over.mk (𝟙 A)) ≪≫ (diskBundle η').mapIso (Over.pullbackObjMkIdIso i)

variable [ExponentiableMorphism η] [ExponentiableMorphism η']

/-- For a pullback square `h : IsPullback i η' η g` with `η` and `η'` exponentiable, the
isomorphism `jetBundle η ⋙ Over.pullback i ≅ Over.pullback i ⋙ jetBundle η'`. It whiskers
`DependentBeckChevalley.chosenPullbackSquare h.toCommSq` by `ExponentiableMorphism.pushforward η`
and `DependentBeckChevalley.dependentProduct h : pushforward η ⋙ Over.pullback g ≅
Over.pullback i ⋙ pushforward η'` by `ChosenPullbacksAlong.pullback η'`; the pullbacks along `i`
and `g` are Mathlib's limit-chosen ones. -/
def jetBundleBaseChange (h : IsPullback i η' η g) :
    jetBundle η ⋙ Over.pullback i ≅ Over.pullback i ⋙ jetBundle η' :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ExponentiableMorphism.pushforward η)
      (DependentBeckChevalley.chosenPullbackSquare h.toCommSq) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DependentBeckChevalley.dependentProduct h)
      (ChosenPullbacksAlong.pullback η') ≪≫
    Functor.associator _ _ _

/-- For a pullback square `h : IsPullback i η' η g`, the forward map of `jetBundleBaseChange h`
is `Adjunction.comonadComparison` of `ExponentiableMorphism.pullbackPushforwardAdj η`,
`ExponentiableMorphism.pullbackPushforwardAdj η'` and the square of left adjoints
`(DependentBeckChevalley.chosenPullbackSquare h.toCommSq).symm :
Over.pullback g ⋙ ChosenPullbacksAlong.pullback η' ≅
ChosenPullbacksAlong.pullback η ⋙ Over.pullback i`. -/
theorem jetBundleBaseChange_hom_eq_comonadComparison (h : IsPullback i η' η g) :
    (jetBundleBaseChange h).hom =
      Adjunction.comonadComparison (ExponentiableMorphism.pullbackPushforwardAdj η)
        (ExponentiableMorphism.pullbackPushforwardAdj η')
        (DependentBeckChevalley.chosenPullbackSquare h.toCommSq).symm := by
  apply NatTrans.ext
  funext E
  rw [Adjunction.comonadComparison_app, Iso.symm_inv, Iso.symm_hom,
    congrArg (fun q ↦ q.app E)
      (DependentBeckChevalley.mate_chosenPullbackSquare_eq_dependentProduct_hom h)]
  simp [jetBundleBaseChange]
  rfl

/-- For a pullback square `h : IsPullback i η' η g` and `E : Over A`, the base change
`jetBundleBaseChange h` respects the counits of `jetComonad η` and `jetComonad η'`:
`(jetBundleBaseChange h).hom.app E ≫ (jetComonad η').ε.app ((Over.pullback i).obj E) =
(Over.pullback i).map ((jetComonad η).ε.app E)`. -/
@[reassoc]
theorem jetBundleBaseChange_hom_app_counit (h : IsPullback i η' η g) (E : Over A) :
    (jetBundleBaseChange h).hom.app E ≫ (jetComonad η').ε.app ((Over.pullback i).obj E) =
      (Over.pullback i).map ((jetComonad η).ε.app E) := by
  rw [jetBundleBaseChange_hom_eq_comonadComparison]
  exact Adjunction.comonadComparison_counit _ _ _ E

/-- For a pullback square `h : IsPullback i η' η g` and `E : Over A`, the base change
`jetBundleBaseChange h` respects the comultiplications of `jetComonad η` and `jetComonad η'`:
writing `β = (jetBundleBaseChange h).hom`,
`β.app E ≫ (jetComonad η').δ.app ((Over.pullback i).obj E) =
(Over.pullback i).map ((jetComonad η).δ.app E) ≫ β.app ((jetBundle η).obj E) ≫
(jetBundle η').map (β.app E)`. -/
@[reassoc]
theorem jetBundleBaseChange_hom_app_comultiplication (h : IsPullback i η' η g) (E : Over A) :
    (jetBundleBaseChange h).hom.app E ≫ (jetComonad η').δ.app ((Over.pullback i).obj E) =
      (Over.pullback i).map ((jetComonad η).δ.app E) ≫
        (jetBundleBaseChange h).hom.app ((jetBundle η).obj E) ≫
          (jetBundle η').map ((jetBundleBaseChange h).hom.app E) := by
  rw [jetBundleBaseChange_hom_eq_comonadComparison]
  exact Adjunction.comonadComparison_comultiplication _ _ _ E

end BaseChange

section ChosenBaseChange

variable {η} {A' B' : C} {i : A' ⟶ A} {η' : A' ⟶ B'} {g : B' ⟶ B}
variable [ChosenPullbacksAlong i] [HasPullbacksAlong g]
variable [ChosenPullbacksAlong η] [ChosenPullbacksAlong η']
variable [ExponentiableMorphism η] [ExponentiableMorphism η']

/-- For a pullback square `h : IsPullback i η' η g` and a chosen pullback functor along `i`, the
isomorphism `jetBundle η ⋙ ChosenPullbacksAlong.pullback i ≅
ChosenPullbacksAlong.pullback i ⋙ jetBundle η'`: `jetBundleBaseChange h` conjugated by
`ChosenPullbacksAlong.pullbackIsoOverPullback i`. The pullback along `g` is limit-chosen. -/
def jetBundleChosenBaseChange (h : IsPullback i η' η g) :
    jetBundle η ⋙ ChosenPullbacksAlong.pullback i ≅
      ChosenPullbacksAlong.pullback i ⋙ jetBundle η' :=
  Functor.isoWhiskerLeft (jetBundle η) (ChosenPullbacksAlong.pullbackIsoOverPullback i) ≪≫
    jetBundleBaseChange h ≪≫
      Functor.isoWhiskerRight (ChosenPullbacksAlong.pullbackIsoOverPullback i).symm
        (jetBundle η')

end ChosenBaseChange

end CategoryTheory.DiskJet
