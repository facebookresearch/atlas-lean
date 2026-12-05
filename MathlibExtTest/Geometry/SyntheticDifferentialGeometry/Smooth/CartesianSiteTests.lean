/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.CartesianOpenSite
import MathlibExt.Geometry.Manifold.Algebra.Precomposition
import MathlibExt.CategoryTheory.Sites.LocallyCartesianClosed
import MathlibExt.CategoryTheory.Sites.SheafRepresentablePresentation
import MathlibExt.CategoryTheory.Sites.SheafYonedaEffectiveEpi

/-!
# Actual reduced Cartesian-site consumers

These examples use Euclidean carriers, sum-dimensional product legs, ball charts and
smooth local inverses. The generated topology is nontrivial in dimension one but has only
maximal covers at dimension zero. General sheaf APIs provide the slice and dependent-product
comparisons on caller-supplied choices; the site has no ambient pullback assumption.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ContDiff Manifold MonoidalCategory
open SyntheticDifferentialGeometry.Smooth
open SyntheticDifferentialGeometry.Smooth.CartesianSpace

universe w t s

namespace MathlibExtTest.Geometry.SyntheticDifferentialGeometry.Smooth.CartesianSiteTests

-- This presentation by natural-number dimensions is local to the equivalence test.
@[instance_reducible]
private def dimensionCategory : SmallCategory ℕ where
  Hom n m := ContMDiffMap 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    𝓘(ℝ, EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) ∞
  id _ := ContMDiffMap.id
  comp f g := g.comp f
  id_comp _ := by apply ContMDiffMap.ext; intro x; rfl
  comp_id _ := by apply ContMDiffMap.ext; intro x; rfl
  assoc _ _ _ := by apply ContMDiffMap.ext; intro x; rfl

-- An actual equivalence preserves the original dimensions and every original smooth arrow.
example :
    let _ : SmallCategory ℕ := dimensionCategory
    Nonempty (ℕ ≌ CartesianSpace) := by
  let _ : SmallCategory ℕ := dimensionCategory
  let F : ℕ ⥤ CartesianSpace :=
    { obj := CartesianSpace.mk, map f := f }
  let G : CartesianSpace ⥤ ℕ :=
    { obj := CartesianSpace.dimension, map f := f }
  exact ⟨{ functor := F, inverse := G, unitIso := Iso.refl _, counitIso := Iso.refl _ }⟩

-- The nominal type preserves every original dimension, with both inverse laws.
example (X : CartesianSpace) : dimensionEquiv.symm (dimensionEquiv X) = X :=
  dimensionEquiv.symm_apply_apply X

example (n : ℕ) : dimensionEquiv (dimensionEquiv.symm n) = n :=
  dimensionEquiv.apply_symm_apply n

-- Both original projection legs and the pairing inverse are used together.
example {T X Y : CartesianSpace} (f : T ⟶ product X Y) :
    prodLift (f ≫ prodFst X Y) (f ≫ prodSnd X Y) = f := prodLift_eta f

example {R T X Y : CartesianSpace} (h : R ⟶ T) (f : T ⟶ X) (g : T ⟶ Y) :
    (h ≫ prodLift f g) ≫ prodFst X Y = h ≫ f := by
  rw [Category.assoc, prodLift_fst]

example (X : CartesianSpace) (f g : X ⟶ (0 : CartesianSpace)) : f = g :=
  zeroIsTerminal.hom_ext f g

-- Dimension zero is terminal even at the level of its literal carrier functions.
example (X : CartesianSpace) (y : X.Carrier) (z : (0 : CartesianSpace).Carrier) :
    constant 0 X y z = y := rfl

example : HasFiniteProducts CartesianSpace := inferInstance

-- Both product projections and the selected cone's universal property are consumed directly.
example {T X Y : CartesianSpace} (f : T ⟶ X) (g : T ⟶ Y) :
    prodLift f g ≫ prodFst X Y = f := prodLift_fst f g

example {T X Y : CartesianSpace} (f : T ⟶ X) (g : T ⟶ Y) :
    prodLift f g ≫ prodSnd X Y = g := prodLift_snd f g

example {R T X Y : CartesianSpace} (h : R ⟶ T) (f : T ⟶ X) (g : T ⟶ Y) :
    h ≫ prodLift f g = prodLift (h ≫ f) (h ≫ g) := comp_prodLift h f g

example (X Y : CartesianSpace) (s : BinaryFan X Y) :
    (productIsLimit X Y).lift s ≫ (productFan X Y).fst = s.fst :=
  (productIsLimit X Y).fac s ⟨WalkingPair.left⟩

example (X Y : CartesianSpace) (s : BinaryFan X Y) :
    (productIsLimit X Y).lift s ≫ (productFan X Y).snd = s.snd :=
  (productIsLimit X Y).fac s ⟨WalkingPair.right⟩

-- A zero-dimensional factor and a two-dimensional factor keep their coordinate order.
example (x : (2 : CartesianSpace).Carrier) :
    prodSnd 0 2 (EuclideanSpace.finAddEquivProd.symm
      ((0 : (0 : CartesianSpace).Carrier), x)) = x :=
  congrArg Prod.snd (EuclideanSpace.finAddEquivProd.apply_symm_apply (0, x))

example (X : CartesianSpace) : IsSmoothOpenEmbedding (𝟙 X) :=
  IsSmoothOpenEmbedding.id X

example {X Y Z : CartesianSpace} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsSmoothOpenEmbedding f) (hg : IsSmoothOpenEmbedding g) :
    IsSmoothOpenEmbedding (f ≫ g) := hg.comp hf

-- Smoothness of the inverse is asserted only at points of the genuine open range.
example (X : CartesianSpace) (x : X.Carrier) {r : ℝ} (hr : 0 < r) :
    IsOpen (Set.range (ballMap X x r)) :=
  (ballMap_isSmoothOpenEmbedding X x hr).isOpen_range

example (X : CartesianSpace) (x : X.Carrier) {r : ℝ} (hr : 0 < r)
    (y : X.Carrier) (hy : y ∈ Metric.ball x r) :
    ContDiffAt ℝ ∞ (Function.invFun (ballMap X x r : X.Carrier → X.Carrier)) y :=
  (ballMap_isSmoothOpenEmbedding X x hr).contDiffAt_invFun
    (by rwa [range_ballMap X x hr])

example (X : CartesianSpace) (x : X.Carrier) {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ ∞ (Function.invFun (ballMap X x r : X.Carrier → X.Carrier))
      (Set.range (ballMap X x r)) :=
  (ballMap_isSmoothOpenEmbedding X x hr).contDiffOn_invFun

-- Both pointwise inverse identities are checked on the actual ball map, not an Iso wrapper.
example (X : CartesianSpace) (x : X.Carrier) {r : ℝ} (hr : 0 < r)
    (y : X.Carrier) :
    Function.invFun (ballMap X x r : X.Carrier → X.Carrier) (ballMap X x r y) = y :=
  Function.leftInverse_invFun (ballMap_isSmoothOpenEmbedding X x hr).1 y

example (X : CartesianSpace) (x : X.Carrier) {r : ℝ} (hr : 0 < r)
    (y : X.Carrier) (hy : y ∈ Metric.ball x r) :
    ballMap X x r (Function.invFun (ballMap X x r : X.Carrier → X.Carrier) y) = y := by
  have hrange : y ∈ Set.range (ballMap X x r) := by
    rwa [range_ballMap X x hr]
  exact Function.invFun_eq hrange

-- The smooth lift is not assumed; it is constructed from the inverse-on-range theorem.
example (X : CartesianSpace) (x : X.Carrier) {r : ℝ} (hr : 0 < r) :
    let hf := ballMap_isSmoothOpenEmbedding X x hr
    hf.lift (ballMap X x r) (fun z ↦ ⟨z, rfl⟩) = 𝟙 X := by
  dsimp only
  exact ((ballMap_isSmoothOpenEmbedding X x hr).lift_unique
    (ballMap X x r) (fun z ↦ ⟨z, rfl⟩) (𝟙 X) (Category.id_comp _)).symm

example (X : CartesianSpace) (x : X.Carrier) {r : ℝ} (hr : 0 < r)
    {Y : CartesianSpace} (g : Y ⟶ X) (hg : ∀ y, g y ∈ Metric.ball x r) :
    ∃ q : Y ⟶ X, q ≫ ballMap X x r = g := by
  have hgrange : ∀ y, g y ∈ Set.range (ballMap X x r) := by
    intro y
    rw [range_ballMap X x hr]
    exact hg y
  exact ⟨(ballMap_isSmoothOpenEmbedding X x hr).lift g hgrange,
    (ballMap_isSmoothOpenEmbedding X x hr).lift_comp g hgrange⟩

-- Every original smooth map gets the actual local ball-refinement square.
example {X Y : CartesianSpace} (g : Y ⟶ X) (y : Y.Carrier) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : Y ⟶ X,
      ballMap Y y r ≫ g = q ≫ ballMap X (g y) 1 :=
  exists_ballLift_of_isLocalDiffeomorphAt (ballMap X (g y) 1) g 0 y
    (ballMap_zero X (g y) 1) ((ballMap_isSmoothOpenEmbedding X (g y) zero_lt_one).2 0)

-- The constructed refinement is a real cover and retains original factorization maps.
example {X Y : CartesianSpace} (g : Y ⟶ X) {r : ℝ} (hr : 0 < r) :
    IsOpenCovering (openCoverRefinement g
      (Presieve.ofArrows (fun _ : X.Carrier ↦ X) (fun x ↦ ballMap X x r))) :=
  openCoverRefinement_isOpenCovering g _ (ballFamily_mem_openCoverCoverage X hr)

-- The refinement definition retains its original factorization maps.
example {X Y Z : CartesianSpace} (g : Y ⟶ X) (S : Presieve X) (u : Z ⟶ Y)
    (hu : openCoverRefinement g S u) :
    ∃ W, ∃ e : W ⟶ X, S e ∧ ∃ q : Z ⟶ W, u ≫ g = q ≫ e := hu.2

example {I : Type t} (U : I → CartesianSpace) {X : CartesianSpace}
    (p : ∀ i, U i ⟶ X) (hp : ∀ i, IsSmoothOpenEmbedding (p i))
    (hj : ∀ x : X.Carrier, ∃ i, ∃ y : (U i).Carrier, p i y = x) :
    Presieve.ofArrows U p ∈ openCoverCoverage X :=
  ofArrows_mem_openCoverCoverage U p hp hj

-- Representable descent includes uniqueness of actual smooth maps on the ball cover.
example (P X : CartesianSpace) {r : ℝ} (hr : 0 < r) :
    (Presieve.ofArrows (fun _ : X.Carrier ↦ X) (fun x ↦ ballMap X x r)).IsSheafFor
      (yoneda.obj P) :=
  openCoverGenerator_isSheafFor_representable P _ (ballFamily_mem_openCoverCoverage X hr)

example (P X : CartesianSpace) (r : ℝ) (f g : X ⟶ P)
    (h : ∀ x : X.Carrier, ballMap X x r ≫ f = ballMap X x r ≫ g) : f = g := by
  apply ContMDiffMap.ext
  intro x
  have hx := ConcreteCategory.congr_hom (h x) (0 : X.Carrier)
  simp only [ConcreteCategory.comp_apply, ballMap_zero] at hx
  exact hx

example : openCoverTopology.Subcanonical := inferInstance

example (S : Sieve (0 : CartesianSpace)) (hS : S ∈ openCoverTopology 0) : S = ⊤ :=
  zero_isCoverTrivialAt S hS

-- Empty generating families cannot cover a nonempty Euclidean carrier, including dimension zero.
example (X : CartesianSpace) : ¬ (⊥ : Presieve X) ∈ openCoverCoverage X := by
  intro h
  obtain ⟨Y, f, hf, y, _⟩ := (show IsOpenCovering (⊥ : Presieve X) from h).exists_preimage 0
  exact hf

-- The actual one-dimensional ball cover is covering and properly smaller than the top sieve.
example :
    let X : CartesianSpace := ⟨1⟩
    let R := Sieve.ofArrows (fun _ : X.Carrier ↦ X) (fun x ↦ ballMap X x 1)
    R ∈ openCoverTopology X ∧ R ≠ ⊤ := by
  let X : CartesianSpace := ⟨1⟩
  let R := Sieve.ofArrows (fun _ : X.Carrier ↦ X) (fun x ↦ ballMap X x 1)
  change R ∈ openCoverTopology X ∧ R ≠ ⊤
  refine ⟨Coverage.mem_toGrothendieck_sieves_of_superset openCoverCoverage
    (Sieve.le_generate _) (ballFamily_mem_openCoverCoverage X zero_lt_one), ?_⟩
  intro htop
  have hid : R (𝟙 X) := htop.symm ▸ (by trivial)
  obtain ⟨c, q, hq⟩ := Sieve.ofArrows.exists hid
  let _ : Nontrivial X.Carrier := by
    change Nontrivial (EuclideanSpace ℝ (Fin 1))
    infer_instance
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ X.Carrier 1
  have hmem : c + v ∈ Set.range (ballMap X c 1) :=
    ⟨q (c + v), (ConcreteCategory.congr_hom hq (c + v)).symm⟩
  rw [range_ballMap X c zero_lt_one] at hmem
  have hv' : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hmem
  exact lt_asymm hv hv'

section Sheafification

local notation "J" => openCoverTopology

-- HasSheafify is derived from the actual small site, with no model-certificate input.
example : HasSheafify J (Type w) := inferInstance

example {P : CartesianSpaceᵒᵖ ⥤ Type w} (x : P.obj (op (0 : CartesianSpace))) :
    (zero_isCoverTrivialAt.sheafifySectionEquiv P).symm
      ((CategoryTheory.toSheafify J P).app (op (0 : CartesianSpace)) x) = x :=
  (zero_isCoverTrivialAt.sheafifySectionEquiv P).symm_apply_apply x

example {P : CartesianSpaceᵒᵖ ⥤ Type w}
    (x : (CategoryTheory.sheafify J P).obj (op (0 : CartesianSpace))) :
    (CategoryTheory.toSheafify J P).app (op (0 : CartesianSpace))
      ((zero_isCoverTrivialAt.sheafifySectionEquiv P).symm x) = x :=
  (zero_isCoverTrivialAt.sheafifySectionEquiv P).apply_symm_apply x

example {P Q : CartesianSpaceᵒᵖ ⥤ Type w} (f : P ⟶ Q)
    (x : (CategoryTheory.sheafify J P).obj (op (0 : CartesianSpace))) :
    (zero_isCoverTrivialAt.sheafifySectionEquiv Q).symm
        ((CategoryTheory.sheafifyMap J f).app (op (0 : CartesianSpace)) x) =
      f.app (op (0 : CartesianSpace)) ((zero_isCoverTrivialAt.sheafifySectionEquiv P).symm x) :=
  zero_isCoverTrivialAt.sheafifySectionEquiv_symm_naturality f x

example {K : Type t} [Category.{s} K] (F : K ⥤ Sheaf J (Type w))
    [HasColimitsOfShape K (Type w)] (k : K) :
    let evalZero := (sheafSections J (Type w)).obj (op (0 : CartesianSpace))
    letI : PreservesColimit F evalZero := zero_isCoverTrivialAt.preservesColimit_sheafSections F
    evalZero.map (colimit.ι F k) ≫ (preservesColimitIso evalZero F).hom =
      colimit.ι (F ⋙ evalZero) k := by
  let evalZero := (sheafSections J (Type w)).obj (op (0 : CartesianSpace))
  let _ : PreservesColimit F evalZero := zero_isCoverTrivialAt.preservesColimit_sheafSections F
  exact ι_preservesColimitIso_hom evalZero F k

-- The exact representable presentation is available on this actual subcanonical topology.
example (B : Sheaf J (Type w)) (k : B.obj.Elementsᵒᵖ) :
    GrothendieckTopology.uliftYonedaEquiv openCoverTopology
      ((Sheaf.representableColimitPresentation J B).ι.app k) = k.unop.val :=
  Sheaf.representableColimitPresentation_ι_uliftYonedaEquiv J B k

-- The actual ball family induces an effective family of represented sheaf maps.
example (X : CartesianSpace) {r : ℝ} (hr : 0 < r) (B : Sheaf J (Type w))
    (f g : (GrothendieckTopology.uliftYoneda.{w} openCoverTopology).obj X ⟶ B)
    (h : ∀ x : X.Carrier,
      (GrothendieckTopology.uliftYoneda.{w} openCoverTopology).map (ballMap X x r) ≫ f =
        (GrothendieckTopology.uliftYoneda.{w} openCoverTopology).map (ballMap X x r) ≫ g) :
    f = g := by
  have hcover : Sieve.ofArrows (fun _ : X.Carrier ↦ X) (fun x ↦ ballMap X x r) ∈ J X :=
    Coverage.mem_toGrothendieck_sieves_of_superset openCoverCoverage (Sieve.le_generate _)
      (ballFamily_mem_openCoverCoverage X hr)
  let _ : EffectiveEpiFamily
      (fun _ : X.Carrier ↦ (GrothendieckTopology.uliftYoneda.{w} openCoverTopology).obj X)
      (fun x ↦ (GrothendieckTopology.uliftYoneda.{w} openCoverTopology).map (ballMap X x r)) :=
    GrothendieckTopology.effectiveEpiFamily_uliftYoneda_of_mem openCoverTopology _ _ hcover
  exact EffectiveEpiFamily.hom_ext _ _ f g h

end Sheafification

section SliceClosure

local notation "J" => openCoverTopology

-- This test-local instance is constructed on each supplied original product structure.
local instance sheafSliceClosed (B : Sheaf J (Type w))
    [CartesianMonoidalCategory (Over B)] : MonoidalClosed (Over B) :=
  Sheaf.overMonoidalClosed J B

variable (B : Sheaf J (Type w)) [CartesianMonoidalCategory (Over B)]

example (U V W : Over B) (f : U ⊗ V ⟶ W) :
    MonoidalClosed.uncurry (MonoidalClosed.curry f) = f :=
  MonoidalClosed.uncurry_curry f

example (U V W : Over B) (f : V ⟶ (ihom U).obj W) :
    MonoidalClosed.curry (MonoidalClosed.uncurry f) = f :=
  MonoidalClosed.curry_uncurry f

example (U V W W' : Over B) (f : U ⊗ V ⟶ W) (g : W ⟶ W') :
    MonoidalClosed.curry (f ≫ g) = MonoidalClosed.curry f ≫ (ihom U).map g :=
  MonoidalClosed.curry_natural_right f g

-- Currying the actual evaluation recovers the identity of the internal Hom.
example (U W : Over B) :
    MonoidalClosed.curry ((ihom.ev U).app W) = 𝟙 ((ihom U).obj W) := by
  rw [← MonoidalClosed.uncurry_id_eq_ev]
  exact MonoidalClosed.curry_uncurry _

variable {A : Sheaf J (Type w)} (f : A ⟶ B) [ChosenPullbacksAlong f]
  [ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f))]

local instance concreteExponentiable : ExponentiableMorphism f :=
  ExponentiableMorphism.ofClosedOver f

-- Both inverses use the actual right adjoint of the caller's chosen pullback.
example (S : Over B) (E : Over A) (m : (ChosenPullbacksAlong.pullback f).obj S ⟶ E) :
    (((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).homEquiv S E).symm
      (((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).homEquiv S E m) = m :=
  (((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).homEquiv S E).symm_apply_apply m

example (S : Over B) (E : Over A)
    (m : S ⟶ ((ExponentiableMorphism.ofClosedOver f).pushforward).obj E) :
    ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).homEquiv S E
      ((((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).homEquiv S E).symm m) = m :=
  (((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).homEquiv S E).apply_symm_apply m

example (S : Over B) :
    (ChosenPullbacksAlong.pullback f).map
        (((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).unit.app S) ≫
      ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).counit.app
        ((ChosenPullbacksAlong.pullback f).obj S) = 𝟙 _ :=
  ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).left_triangle_components S

example (E : Over A) :
    ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).unit.app
        (((ExponentiableMorphism.ofClosedOver f).pushforward).obj E) ≫
      ((ExponentiableMorphism.ofClosedOver f).pushforward).map
        (((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).counit.app E) = 𝟙 _ :=
  ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).right_triangle_components E

-- The constructed unit is natural for every parameter-family map.
example {S T : Over B} (h : S ⟶ T) :
    h ≫ ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).unit.app T =
      ((ExponentiableMorphism.ofClosedOver f).pullbackPushforwardAdj).unit.app S ≫
        ((ExponentiableMorphism.ofClosedOver f).pushforward).map
          ((ChosenPullbacksAlong.pullback f).map h) :=
  ExponentiableMorphism.coev_naturality f h

section Identity

variable [ChosenPullbacksAlong (𝟙 B)]
  [ChosenPullbacksAlong (curryRightUnitorHom (Over.mk (𝟙 B)))]

example :
    let e := ExponentiableMorphism.pushforwardId B
    e.hom ≫ e.inv = 𝟙 _ ∧ e.inv ≫ e.hom = 𝟙 _ := by
  dsimp only
  exact ⟨(ExponentiableMorphism.pushforwardId B).hom_inv_id,
    (ExponentiableMorphism.pushforwardId B).inv_hom_id⟩

example :
    ((ExponentiableMorphism.ofClosedOver (𝟙 B)).pullbackPushforwardAdj).unit ≫
        (ChosenPullbacksAlong.pullback (𝟙 B)).whiskerLeft
          (ExponentiableMorphism.pushforwardId B).hom =
      (ExponentiableMorphism.id B).pullbackPushforwardAdj.unit :=
  ExponentiableMorphism.unit_pushforwardId_hom B

example :
    Functor.whiskerRight (ExponentiableMorphism.pushforwardId B).hom
        (ChosenPullbacksAlong.pullback (𝟙 B)) ≫
      (ExponentiableMorphism.id B).pullbackPushforwardAdj.counit =
        ((ExponentiableMorphism.ofClosedOver (𝟙 B)).pullbackPushforwardAdj).counit :=
  ExponentiableMorphism.pushforwardId_hom_counit B

end Identity

section Composition

variable {C : Sheaf J (Type w)} (g : B ⟶ C) [CartesianMonoidalCategory (Over C)]
  [ChosenPullbacksAlong g] [ChosenPullbacksAlong (f ≫ g)]
  [ChosenPullbacksAlong (curryRightUnitorHom (Over.mk g))]
  [ChosenPullbacksAlong (curryRightUnitorHom (Over.mk (f ≫ g)))]

-- These Isos compare the actual independently chosen dependent-product dictionaries.
example :
    let e := ExponentiableMorphism.pushforwardComp f g
    e.hom ≫ e.inv = 𝟙 _ ∧ e.inv ≫ e.hom = 𝟙 _ := by
  dsimp only
  exact ⟨(ExponentiableMorphism.pushforwardComp f g).hom_inv_id,
    (ExponentiableMorphism.pushforwardComp f g).inv_hom_id⟩

example :
    ((ExponentiableMorphism.ofClosedOver (f ≫ g)).pullbackPushforwardAdj).unit ≫
        (ChosenPullbacksAlong.pullback (f ≫ g)).whiskerLeft
          (ExponentiableMorphism.pushforwardComp f g).hom =
      (ExponentiableMorphism.comp f g).pullbackPushforwardAdj.unit :=
  ExponentiableMorphism.unit_pushforwardComp_hom f g

example :
    Functor.whiskerRight (ExponentiableMorphism.pushforwardComp f g).hom
        (ChosenPullbacksAlong.pullback (f ≫ g)) ≫
      (ExponentiableMorphism.comp f g).pullbackPushforwardAdj.counit =
        ((ExponentiableMorphism.ofClosedOver (f ≫ g)).pullbackPushforwardAdj).counit :=
  ExponentiableMorphism.pushforwardComp_hom_counit f g

end Composition

end SliceClosure

-- The generic algebra-map extension acts on the actual original Cartesian functions.
example {X Y : CartesianSpace} (f : X ⟶ Y)
    (h : C^∞⟮𝓘(ℝ, Y.Carrier), Y.Carrier; ℝ⟯) (x : X.Carrier) :
    ContMDiffMap.compRightAlgHom ℝ ℝ f h x = h (f x) := rfl

-- Cartesian covers now instantiate the same regular-map framework used by the polydisc sites.
example (X : CartesianSpace) (x : X.Carrier) (r : ℝ) :
    (toTopCat.map (ballMap X x r)) 0 = x := ballMap_zero X x r

example (X : CartesianSpace) {r : ℝ} (hr : 0 < r) :
    localMapStructure.IsOpenCovering
      (Presieve.ofArrows (fun _ : X.Carrier ↦ X) (fun x ↦ ballMap X x r)) := by
  constructor
  · apply (Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff
      (toTopCat ⋙ forget TopCat)).mpr
    exact fun (x : X.Carrier) ↦ ⟨x, (0 : X.Carrier), ballMap_zero X x r⟩
  · intro U f hf
    obtain ⟨x⟩ := hf
    exact ballMap_isSmoothOpenEmbedding X x hr

example {X Y : CartesianSpace} (g : Y ⟶ X) (S : Presieve X) :
    openCoverRefinement g S = localMapStructure.pullbackRefinement S g := by
  funext V k
  apply propext
  constructor
  · rintro ⟨hk, W, e, he, q, hq⟩
    exact ⟨hk, W, q, e, he, hq.symm⟩
  · rintro ⟨hk, W, q, e, he, hq⟩
    exact ⟨hk, W, e, he, q, hq.symm⟩

end MathlibExtTest.Geometry.SyntheticDifferentialGeometry.Smooth.CartesianSiteTests
