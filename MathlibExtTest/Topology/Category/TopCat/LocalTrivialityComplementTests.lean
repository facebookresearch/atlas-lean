/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Category.TopCat.LocalTriviality
import MathlibExt.Topology.Category.TopCat.TrivialBundlePushoutComplement
import MathlibExt.CategoryTheory.FixedFiberGauge
import Mathlib.Topology.Category.TopCat.Monoidal
import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement
import MathlibExt.Topology.Category.TopCat.Colimits.FiniteClosedColimit
import MathlibExt.Topology.Category.TopCat.DeltaGeneratedOpen
import MathlibExt.Topology.Category.TopCat.ProdPushoutSymm
import Mathlib.Topology.Convenient.GeneratedBy
import Mathlib.CategoryTheory.Types.Basic

/-!
# A two-point collapse and a product bundle over its nonempty complement

The discrete two-point space maps constantly to its first point. This map factors through a
single point, has closed proper range, and is noninjective. The identity-on-the-top pushout
square therefore tests the complement API without an injectivity hypothesis. The untouched
second point supports an actual product bundle with a two-point fiber and a fiber-flip gauge.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Topology

namespace MathlibExtTest.TopCatTwoPointProductBundle

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩
local instance : TopologicalSpace PUnit := ⊥
local instance : DiscreteTopology PUnit := ⟨rfl⟩

abbrev Two : TopCat.{0} := TopCat.of Bool
abbrev Point : TopCat.{0} := TopCat.of PUnit

/-- The raw continuous collapse to one point. -/
def collapseToPoint : Two ⟶ Point := TopCat.const PUnit.unit

/-- The point is included as the first point of the two-point base. -/
def includePoint : Point ⟶ Two := TopCat.const false

/-- The closed-range noninjective leg of the pushout. -/
def collapse : Two ⟶ Two := TopCat.const false

lemma collapse_factor : collapseToPoint ≫ includePoint = collapse := rfl

lemma two_points_distinct : (false : Two) ≠ true := by decide

lemma collapseToPoint_not_injective : ¬ Function.Injective collapseToPoint.hom := by
  intro h
  have hbad : (false : Bool) = true := h rfl
  cases hbad

lemma collapse_not_injective : ¬ Function.Injective collapse.hom := by
  intro h
  have hbad : (false : Bool) = true := h rfl
  cases hbad

lemma collapse_range : Set.range collapse.hom = ({false} : Set Two) := by
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact Set.mem_singleton false
  · intro hb
    have h : b = false := Set.mem_singleton_iff.mp hb
    subst b
    exact ⟨false, rfl⟩

lemma collapse_closed_range : IsClosed (Set.range collapse.hom) := by
  rw [collapse_range]
  exact isClosed_singleton

lemma collapseToPoint_closed_range : IsClosed (Set.range collapseToPoint.hom) := by
  have h : Set.range collapseToPoint.hom = Set.univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      cases x
      exact ⟨false, rfl⟩
  rw [h]
  exact isClosed_univ

/-- A genuine pushout with a noninjective right leg and a nonempty open complement. -/
def collapseSquare : IsPushout (𝟙 Two) collapse collapse (𝟙 Two) :=
  IsPushout.of_id_fst

abbrev Complement : Set Two := (Set.range collapse.hom)ᶜ
abbrev ComplementSpace : TopCat.{0} := TopCat.of ↥Complement

lemma true_mem_complement : (true : Two) ∈ Complement := by
  rw [Set.mem_compl_iff, collapse_range]
  simp

lemma false_not_mem_complement : (false : Two) ∉ Complement := by
  rw [Set.mem_compl_iff, collapse_range]
  simp

lemma complement_open : IsOpen Complement := collapse_closed_range.isOpen_compl

lemma complement_nonempty : Set.Nonempty Complement := ⟨true, true_mem_complement⟩

def complementPoint : ComplementSpace := ⟨true, true_mem_complement⟩

/-- The ambient bundle is the ordinary Cartesian product projection. -/
abbrev productProjection : Two ⊗ Two ⟶ Two := CartesianMonoidalCategory.fst Two Two

/-- Its fixed-fiber data come from the native binary-product limit. -/
def productBundle : TrivialBundleWithFiber Two productProjection where
  r := CartesianMonoidalCategory.snd Two Two
  isLimit := CartesianMonoidalCategory.tensorProductIsBinaryProduct Two Two

/-- A product model over any actual subspace, constructed by the raw product universal property. -/
def productOverSubset (S : Set Two) :
    MorphismProperty.TrivialBundleWithFiberOver Two productProjection (TopCat.subspaceIncl S) where
  E' := (TopCat.of ↥S) ⊗ Two
  p' := CartesianMonoidalCategory.fst (TopCat.of ↥S) Two
  t := TopCat.subspaceIncl S ⊗ₘ 𝟙 Two
  sq := by
    apply IsPullback.mk'
    · apply TopCat.hom_ext
      ext x
      rfl
    · intro Z a b hab hap
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro z
      apply Prod.ext
      · exact ConcreteCategory.congr_hom hap z
      · have hv : ((a ≫ (TopCat.subspaceIncl S ⊗ₘ 𝟙 Two)) z : Two × Two) =
            (b ≫ (TopCat.subspaceIncl S ⊗ₘ 𝟙 Two)) z :=
          ConcreteCategory.congr_hom hab z
        exact congrArg (fun x : Two × Two => x.2) hv
    · intro Z a b hab
      refine ⟨CartesianMonoidalCategory.lift b
        (a ≫ CartesianMonoidalCategory.snd Two Two), ?_, ?_⟩
      · apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro z
        apply Prod.ext
        · exact (ConcreteCategory.congr_hom hab z).symm
        · rfl
      · exact CartesianMonoidalCategory.lift_fst _ _
  trivial :=
    { r := CartesianMonoidalCategory.snd (TopCat.of ↥S) Two
      isLimit := CartesianMonoidalCategory.tensorProductIsBinaryProduct (TopCat.of ↥S) Two }

/-- The original product data over the untouched point. -/
def complementBundle := productOverSubset Complement

/-- The ambient comparison is the actual identity pullback of the product projection. -/
def productIdentitySquare : IsPullback (𝟙 (Two ⊗ Two)) productProjection
    productProjection (𝟙 Two) := IsPullback.of_id_fst

lemma complementBundle_fiber :
    complementBundle.trivial.r =
      complementBundle.t ≫ CartesianMonoidalCategory.snd Two Two := by
  change CartesianMonoidalCategory.snd ComplementSpace Two =
    (TopCat.subspaceIncl Complement ⊗ₘ 𝟙 Two) ≫ CartesianMonoidalCategory.snd Two Two
  simp only [CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]

/-- Directly consume the actual complement transport constructor. -/
def transportedBundle :=
  TopCat.trivialBundleWithFiberOverPushoutComplement collapseSquare collapse_closed_range
    productIdentitySquare complementBundle

/-- Directly consume the reverse ambient-complement constructor. -/
def reverseBundle :=
  TopCat.trivialBundleWithFiberOverComplementOfAmbient productIdentitySquare
    transportedBundle (fun _ hx => hx)

lemma transportedBundle_fiber :
    transportedBundle.trivial.r =
      transportedBundle.t ≫ CartesianMonoidalCategory.snd Two Two := by
  let f : transportedBundle.E' ⟶ complementBundle.E' :=
    Limits.pullback.fst complementBundle.p'
      (TopCat.pushoutComplementBaseIso collapseSquare collapse_closed_range).inv
  have hf : transportedBundle.trivial.r = f ≫ complementBundle.trivial.r :=
    TopCat.trivialBundleWithFiberOverPushoutComplement_fiber collapseSquare
      collapse_closed_range productIdentitySquare complementBundle
  have hm : transportedBundle.t = f ≫ complementBundle.t := by
    have h := TopCat.trivialBundleWithFiberOverPushoutComplement_map collapseSquare
      collapse_closed_range productIdentitySquare complementBundle
    exact h.trans (Category.comp_id (f ≫ complementBundle.t))
  calc
    transportedBundle.trivial.r = f ≫ complementBundle.trivial.r := hf
    _ = f ≫ (complementBundle.t ≫ CartesianMonoidalCategory.snd Two Two) :=
      congrArg (fun q : complementBundle.E' ⟶ Two => f ≫ q) complementBundle_fiber
    _ = (f ≫ complementBundle.t) ≫ CartesianMonoidalCategory.snd Two Two :=
      (Category.assoc _ _ _).symm
    _ = transportedBundle.t ≫ CartesianMonoidalCategory.snd Two Two :=
      congrArg (fun q : transportedBundle.E' ⟶ Two ⊗ Two =>
        q ≫ CartesianMonoidalCategory.snd Two Two) hm.symm

/-- Restriction is sampled through its actual canonical pullback data laws. -/
def restrictedBundle :=
  TopCat.trivialBundleWithFiberOverSubset complementBundle
    (U := Complement) (fun _ hx => hx)

example : restrictedBundle.E' =
    Limits.pullback complementBundle.p'
      (TopCat.subspaceInclOfSubset (show Complement ⊆ Complement from fun _ hx => hx)) :=
  TopCat.trivialBundleWithFiberOverSubset_total complementBundle (fun _ hx => hx)

example : restrictedBundle.p' =
    Limits.pullback.snd complementBundle.p'
      (TopCat.subspaceInclOfSubset (show Complement ⊆ Complement from fun _ hx => hx)) :=
  TopCat.trivialBundleWithFiberOverSubset_projection complementBundle (fun _ hx => hx)

/-- The raw ambient point and base point determine a point in the returned pullback.
No trivialization inverse is used to select it. -/
def transportedPoint : Point ⟶ transportedBundle.E' :=
  transportedBundle.sq.lift (TopCat.const (true, true)) (TopCat.const complementPoint) (by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl)

lemma transportedPoint_ambient :
    transportedPoint ≫ transportedBundle.t = TopCat.const (true, true) :=
  transportedBundle.sq.lift_fst _ _ _

lemma transportedPoint_base :
    transportedPoint ≫ transportedBundle.p' = TopCat.const complementPoint :=
  transportedBundle.sq.lift_snd _ _ _

/-- The reverse construction is also sampled by independently specified raw points. -/
def reversePoint : Point ⟶ reverseBundle.E' :=
  reverseBundle.sq.lift (TopCat.const (true, false)) (TopCat.const complementPoint) (by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl)

lemma reversePoint_ambient :
    reversePoint ≫ reverseBundle.t = TopCat.const (true, false) :=
  reverseBundle.sq.lift_fst _ _ _

lemma reversePoint_base :
    reversePoint ≫ reverseBundle.p' = TopCat.const complementPoint :=
  reverseBundle.sq.lift_snd _ _ _

/-- A genuine nonidentity gauge exchanges the two fiber points and fixes the base. -/
def flipHomeomorph : (Bool × Bool) ≃ₜ (Bool × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by rcases x with ⟨b, f⟩; cases f <;> rfl
  right_inv x := by rcases x with ⟨b, f⟩; cases f <;> rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

def flipGauge : FixedFiberGauge Two Two where
  e := TopCat.isoOfHomeo flipHomeomorph
  hom_fst := by apply TopCat.hom_ext; ext x; rfl

def flippedProductBundle := productBundle.gauge flipGauge

example : collapse false = collapse true ∧ (false : Two) ≠ true := ⟨rfl, two_points_distinct⟩

example : collapseToPoint false = collapseToPoint true ∧
    ¬ Function.Injective collapseToPoint.hom := ⟨rfl, collapseToPoint_not_injective⟩

example : IsClosed (Set.range collapse.hom) ∧ Set.Nonempty Complement :=
  ⟨collapse_closed_range, complement_nonempty⟩

example : productProjection (true, false) = true ∧ productBundle.r (true, false) = false :=
  ⟨rfl, rfl⟩

example : complementBundle.t (complementPoint, false) = (true, false) := rfl

example : complementBundle.p' (complementPoint, true) = complementPoint ∧
    complementBundle.trivial.r (complementPoint, true) = true := ⟨rfl, rfl⟩

example : flippedProductBundle.r (true, false) = true ∧
    productProjection (flipGauge.e.hom (true, false)) = true := ⟨rfl, rfl⟩

example : flipGauge.e.hom (true, false) ≠ (true, false) := by
  change (true, true) ≠ (true, false)
  decide

/-- The categorical local-triviality API is applied to the independently built product data. -/
example : TopCat.IsLocallyTrivialAt productProjection Two (true : Two) :=
  TopCat.isLocallyTrivialAt_of_open_subset complementBundle complement_open
    true_mem_complement (fun _ hx => hx)

/-- The pushout-local-triviality API sees the untouched second point. -/
example : TopCat.IsLocallyTrivialAt productProjection Two (true : Two) :=
  TopCat.isLocallyTrivialAt_of_isPushout_compl_range collapseSquare collapse_closed_range
    productIdentitySquare complementBundle true_mem_complement

example : transportedBundle.t (transportedPoint PUnit.unit) = (true, true) :=
  ConcreteCategory.congr_hom transportedPoint_ambient PUnit.unit

example : transportedBundle.trivial.r (transportedPoint PUnit.unit) = true := by
  have hp : transportedBundle.t (transportedPoint PUnit.unit) = ((true, true) : Two × Two) :=
    ConcreteCategory.congr_hom transportedPoint_ambient PUnit.unit
  have hf := congrArg (fun q : transportedBundle.E' ⟶ Two =>
    q (transportedPoint PUnit.unit)) transportedBundle_fiber
  exact hf.trans (congrArg (fun x : Two × Two => x.2) hp)

example : transportedBundle.p' (transportedPoint PUnit.unit) = complementPoint :=
  ConcreteCategory.congr_hom transportedPoint_base PUnit.unit

example : reverseBundle.t (reversePoint PUnit.unit) = (true, false) :=
  ConcreteCategory.congr_hom reversePoint_ambient PUnit.unit

example : reverseBundle.p' (reversePoint PUnit.unit) = complementPoint :=
  ConcreteCategory.congr_hom reversePoint_base PUnit.unit

example : IsHomeomorph (Complement.restrictPreimage (𝟙 Two)) :=
  TopCat.isHomeomorph_restrictPreimage_compl_range_of_isPushout collapseSquare collapse_closed_range


/-- The sum quotient retains the noninjective old leg and the untouched new point. -/
example : IsQuotientMap (Sum.elim collapse (𝟙 Two) : Two ⊕ Two → Two) :=
  TopCat.isQuotientMap_sumElim_of_isPushout collapseSquare

example : (Sum.elim collapse (𝟙 Two) : Two ⊕ Two → Two) (Sum.inl true) = false ∧
    (Sum.elim collapse (𝟙 Two) : Two ⊕ Two → Two) (Sum.inr true) = true := ⟨rfl, rfl⟩

/-- The fixed-left product square is still an actual identity-top pushout. -/
private def fixedLeftSquare : IsPushout
    (prod.map (𝟙 Two) (𝟙 Two)) (prod.map (𝟙 Two) collapse)
    (prod.map (𝟙 Two) collapse) (prod.map (𝟙 Two) (𝟙 Two)) := by
  have h_id : prod.map (𝟙 Two) (𝟙 Two) = 𝟙 (Two ⨯ Two) := by
    apply prod.hom_ext <;> simp
  rw [h_id]
  exact IsPushout.of_id_fst

example : IsPushout
    (prod.map (𝟙 Two) (𝟙 Two)) (prod.map collapse (𝟙 Two))
    (prod.map collapse (𝟙 Two)) (prod.map (𝟙 Two) (𝟙 Two)) :=
  TopCat.isPushout_prod_map_fixedRight_of_fixedLeft fixedLeftSquare

/-- Two singleton inclusions exhibit the actual finite discrete colimit. -/
private def singletonCofan : Cofan (fun _ : Bool => Point) :=
  Cofan.mk Two (fun b => TopCat.const b)

private def singletonTypeColimit : IsColimit ((forget TopCat).mapCocone singletonCofan) where
  desc s := TypeCat.ofHom (fun b : Bool => s.ι.app ⟨b⟩ PUnit.unit)
  fac s j := by
    apply ConcreteCategory.hom_ext
    intro x
    cases x
    rfl
  uniq s m hm := by
    apply ConcreteCategory.hom_ext
    intro b
    exact ConcreteCategory.congr_hom (hm ⟨b⟩) PUnit.unit

private lemma singletonLegClosed (j : Discrete Bool) :
    IsClosedEmbedding (singletonCofan.ι.app j : Point → Two) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact (singletonCofan.ι.app j).hom.continuous
  · intro x y _
    exact Subsingleton.elim (show PUnit.{1} from x) (show PUnit.{1} from y)
  · intro S _
    exact isClosed_discrete (show Set Bool from (singletonCofan.ι.app j) '' S)

private def singletonTopColimit : IsColimit singletonCofan :=
  TopCat.isColimitOfIsColimitForgetOfIsClosedEmbedding singletonCofan
    singletonTypeColimit singletonLegClosed

private def reversedSingletonCofan : Cofan (fun _ : Bool => Point) :=
  Cofan.mk Two (fun b => TopCat.const (!b))

example : singletonTopColimit.desc reversedSingletonCofan (true : Two) = false := by
  have h := ConcreteCategory.congr_hom
    (singletonTopColimit.fac reversedSingletonCofan ⟨true⟩) PUnit.unit
  exact h

private def pointSection : Two ⟶ Two ⊗ Two :=
  CartesianMonoidalCategory.lift (𝟙 Two) (TopCat.const false)

private lemma singletonSectionClosed (j : Discrete Bool) :
    IsClosedEmbedding
      (singletonCofan.ι.app j ≫ pointSection : Point → (Two ⊗ Two : TopCat.{0})) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact (singletonCofan.ι.app j ≫ pointSection).hom.continuous
  · intro x y _
    exact Subsingleton.elim (show PUnit.{1} from x) (show PUnit.{1} from y)
  · intro S _
    exact isClosed_discrete
      (show Set (Bool × Bool) from (singletonCofan.ι.app j ≫ pointSection) '' S)

example : IsClosedEmbedding (pointSection : Two → (Two ⊗ Two : TopCat.{0})) := by
  apply TopCat.isClosedEmbedding_of_isColimit singletonCofan pointSection singletonTopColimit
  · intro x y h
    exact congrArg Prod.fst h
  · exact singletonSectionClosed

/-- Discrete Bool is generated by a quotient of two generated singleton spaces. -/
private def singletonSum : PUnit ⊕ PUnit → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

private lemma singletonSumQuotient : IsQuotientMap singletonSum := by
  rw [isQuotientMap_iff]
  refine ⟨(isCoinducing_iff).2 (fun U => ⟨fun _ => isOpen_discrete _,
    fun _ => isOpen_discrete _⟩), ?_⟩
  intro b
  cases b
  · exact ⟨Sum.inl PUnit.unit, rfl⟩
  · exact ⟨Sum.inr PUnit.unit, rfl⟩

private instance : DeltaGeneratedSpace Bool :=
  singletonSumQuotient.{0, 0}.isGeneratedBy

private instance complementGenerated : DeltaGeneratedSpace Complement :=
  IsOpen.deltaGeneratedSpace complement_open

example : DeltaGeneratedSpace Complement := complementGenerated

private def baseFlip : Two ≅ Two :=
  TopCat.isoOfHomeo
    { toFun := Bool.not
      invFun := Bool.not
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

private instance : DeltaGeneratedSpace (baseFlip.hom ⁻¹' Complement) :=
  IsOpen.deltaGeneratedSpace (complement_open.preimage baseFlip.hom.hom.continuous)

private def flippedRestriction : TopCat.of (baseFlip.hom ⁻¹' Complement) ⟶ ComplementSpace :=
  TopCat.subspaceMap baseFlip.hom (fun _ hx => hx)

private instance flippedRestrictionIso : IsIso flippedRestriction := by
  letI : IsIso (TopCat.toDeltaGenerated.map baseFlip.hom) := inferInstance
  exact TopCat.isIso_subspaceMap_of_toDeltaGenerated_map_isIso baseFlip.hom Complement

example : IsIso flippedRestriction := flippedRestrictionIso

example : flippedRestriction ⟨false, by
    change (true : Two) ∈ Complement
    exact true_mem_complement⟩ = complementPoint := by
  apply Subtype.ext
  rfl

/-- The native product trivialization bridges to the categorical predicate without
adding a nonempty-fiber assumption to the public bridge. -/
private def nativeProductTrivialization : Bundle.Trivialization Two productProjection where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.refl (Two × Two)
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := by
    change (Set.univ : Set (Two × Two)) = productProjection ⁻¹' Set.univ
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
  target_eq := by
    change (Set.univ : Set (Two × Two)) = Set.univ ×ˢ Set.univ
    ext x
    exact ⟨fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩, fun _ => Set.mem_univ _⟩
  proj_toFun := by intros; rfl

example : TopCat.IsLocallyTrivialAt productProjection Two (true : Two) :=
  TopCat.isLocallyTrivialAt_of_trivialization nativeProductTrivialization
    (Set.mem_univ _)

example : (TopCat.trivialBundleWithFiberOverOfTrivialization
    nativeProductTrivialization).t ⟨(true, false), Set.mem_univ _⟩ = (true, false) := rfl

example (pt : Two) : TopCat.IsLocallyTrivialAt productProjection Two pt :=
  TopCat.isLocallyTrivialAt_of_trivialization nativeProductTrivialization (Set.mem_univ pt)

/-- The reverse bridge uses the original product presentation on the proper open complement.
The nonempty fiber supplies the total function required by native domain extension. -/
private noncomputable def nativeComplementTrivialization :
    Bundle.Trivialization Two productProjection :=
  TopCat.trivializationOfTrivialBundleWithFiberOver complementBundle complement_open
    ⟨true, true_mem_complement⟩

example : nativeComplementTrivialization.baseSet = Complement :=
  TopCat.trivializationOfTrivialBundleWithFiberOver_baseSet complementBundle complement_open
    ⟨true, true_mem_complement⟩

example : (nativeComplementTrivialization (true, true)).1 = (true : Two) := by
  have h_base : nativeComplementTrivialization.baseSet = Complement :=
    TopCat.trivializationOfTrivialBundleWithFiberOver_baseSet complementBundle complement_open
      ⟨true, true_mem_complement⟩
  have hx : (true, true) ∈ nativeComplementTrivialization.source := by
    rw [nativeComplementTrivialization.source_eq, h_base]
    exact true_mem_complement
  exact nativeComplementTrivialization.proj_toFun (true, true) hx

example : ∃ e : Bundle.Trivialization Two productProjection, (true : Two) ∈ e.baseSet :=
  (TopCat.isLocallyTrivialAt_iff_exists_trivialization (p := productProjection)).mp
    (TopCat.isLocallyTrivialAt_of_open_subset complementBundle complement_open
      true_mem_complement (fun _ hx => hx))

end MathlibExtTest.TopCatTwoPointProductBundle
