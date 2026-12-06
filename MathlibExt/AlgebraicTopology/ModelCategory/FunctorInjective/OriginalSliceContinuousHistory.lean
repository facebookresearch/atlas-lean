/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.ModelCategory.FunctorInjective.OriginalSliceBirth
public import MathlibExt.CategoryTheory.SmallObject.GoodCellTree.CompactRootBaseChange
public import MathlibExt.CategoryTheory.SmallObject.GoodCellTree.OriginalSliceFilteredUnion
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

/-!
# The continuous original compatible-slice history

The original well-order on all component labels and the original BEFORE and AFTER maps assemble
a continuous `TransfiniteCompositionOfShape` of the same diagram morphism. This generic core of
`OriginalTransfiniteSliceFiltration` does not reselect any original component tree or map.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w t uD vD uC vC

namespace CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration

open Limits DiagramActionCapture DiagramSliceExtensions DiagramSliceExhaustion
open OriginalSliceFilteredUnion

variable {D : Type uD} [Category.{vD} D] {C : Type uC} [Category.{vC} C]
  {alpha : Type t} {s : alpha → Arrow C} {F G : D ⥤ C} {f : F ⟶ G}
  {P : D → Type w} [∀ d, PartialOrder (P d)]
  (theta : PointwiseCellTreePresentation (s := s) f P)
  (L : ∀ d, LowerSetColimitData (theta.component d).tree.diagram)
  (chi : Cardinal.{w}) [Fact chi.IsRegular]

variable [LocallySmall.{w} C] [HasBinaryCoproducts C]
  (hUncountable : Cardinal.aleph0 < chi) (hArrow : HasCardinalLT (Arrow D) chi)
  (good : ∀ d, (theta.component d).tree.IsGood chi)

/-- The history carrier is exactly the unbounded disjoint union of original component labels. -/
def HistoryIndex := Σ d : D, P d

/-- Well-order the same full original label carrier, without imposing a cardinal bound on it. -/
instance historyIndexLinearOrder : LinearOrder (HistoryIndex (P := P)) := by
  classical
  exact linearOrderOfSTO WellOrderingRel

/-- The chosen order on the full original label carrier is genuinely well-founded. -/
instance historyIndexWellFounded : WellFoundedLT (HistoryIndex (P := P)) :=
  WellOrderingRel.isWellOrder.wf

/-- The seed contains the current original label and all its original component predecessors. -/
abbrev birthSeed (p : HistoryIndex (P := P)) : Supports (P := P) chi :=
  seedFor theta chi good p.1 p.2

/-- A recursion entry contains its actual original BEFORE and its internally produced birth. -/
structure Entry (p : HistoryIndex (P := P)) where
  /-- The accumulated original compatible slice. -/
  before : OriginalSlice theta L
  /-- The actual next bounded patch and original intersection. -/
  birth : Birth theta L chi before (birthSeed theta chi good p)

/-- The actual AFTER of a recursion entry is its original lower-union pushout. -/
abbrev Entry.after {p : HistoryIndex (P := P)} (E : Entry theta L chi good p) :
    OriginalSlice theta L := E.birth.after

/-- A step uses only earlier entries, the actual lower-union UPs and the next bounded birth. -/
def entryStep (p : HistoryIndex (P := P))
    (prior : ∀ j : HistoryIndex (P := P), j < p → Entry theta L chi good j) :
    Entry theta L chi good p :=
  let B := familyBefore (fun j : Set.Iio p => (prior j.1 j.2).after)
  { before := B
    birth := nextBirth theta L chi hUncountable hArrow good B (birthSeed theta chi good p) }

/-- Construct the full original history by genuine well-founded recursion. -/
def history : ∀ p : HistoryIndex (P := P), Entry theta L chi good p :=
  wellFounded_lt.fix (entryStep theta L chi hUncountable hArrow good)

/-- The actual recursively constructed entry retains its original step equation. -/
theorem history_eq (p : HistoryIndex (P := P)) :
    history theta L chi hUncountable hArrow good p =
      entryStep theta L chi hUncountable hArrow good p
        (fun j _ => history theta L chi hUncountable hArrow good j) :=
  WellFounded.fix_eq _ _ _

/-- Induction constructs all earlier original AFTER-to-BEFORE inclusions.
It proves that every actual recursion input is compatible. -/
theorem existsHistoryEarlierInclusion (p : HistoryIndex (P := P)) :
    ∀ j, j < p → Nonempty (OriginalSlice.Inclusion
      (history theta L chi hUncountable hArrow good j).after
      (history theta L chi hUncountable hArrow good p).before) := by
  apply wellFounded_lt.induction p
  intro p ih
  have hc : Compatible
      (fun j : Set.Iio p => (history theta L chi hUncountable hArrow good j.1).after) := by
    intro i j hij
    by_cases heq : i = j
    · subst j
      exact ⟨identityInclusion _⟩
    · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (fun h => heq (Subtype.ext h))
      obtain ⟨h⟩ := ih j.1 j.2 i.1 hlt
      exact ⟨composeInclusion h
        (history theta L chi hUncountable hArrow good j.1).birth.beforeInclusion⟩
  intro j hj
  rw [history_eq theta L chi hUncountable hArrow good p]
  exact ⟨familyBeforeInclusion _ hc ⟨j, hj⟩⟩

/-- The actual full earlier original inclusion is chosen from the proved induction invariant. -/
def historyEarlierInclusion (j p : HistoryIndex (P := P)) (hjp : j < p) :
    OriginalSlice.Inclusion (history theta L chi hUncountable hArrow good j).after
      (history theta L chi hUncountable hArrow good p).before :=
  Classical.choice
    (existsHistoryEarlierInclusion theta L chi hUncountable hArrow good p j hjp)

/-- The constructed AFTER history has every original natural inclusion on ordered pairs. -/
theorem historyCompatible : Compatible
    (fun p => (history theta L chi hUncountable hArrow good p).after) := by
  intro a b hab
  rcases eq_or_lt_of_le hab with h | h
  · subst b
    exact ⟨identityInclusion _⟩
  · exact ⟨composeInclusion
      (historyEarlierInclusion theta L chi hUncountable hArrow good a b h)
      (history theta L chi hUncountable hArrow good b).birth.beforeInclusion⟩

/-- Every actual earlier subfamily is compatible, including the empty initial subfamily. -/
theorem historyBelowCompatible (p : HistoryIndex (P := P)) : Compatible
    (fun j : Set.Iio p => (history theta L chi hUncountable hArrow good j.1).after) := by
  intro a b hab
  exact historyCompatible theta L chi hUncountable hArrow good a.1 b.1 hab

/-- The actual accumulated original slice immediately before an original label. -/
abbrev before (p : HistoryIndex (P := P)) : OriginalSlice theta L :=
  (history theta L chi hUncountable hArrow good p).before

/-- The actual accumulated original slice after its constructed bounded birth. -/
abbrev after (p : HistoryIndex (P := P)) : OriginalSlice theta L :=
  (history theta L chi hUncountable hArrow good p).after

/-- The actual birth retains its bounded patch, original overlap and both full natural maps. -/
abbrev birth (p : HistoryIndex (P := P)) :
    Birth theta L chi (before theta L chi hUncountable hArrow good p)
      (birthSeed theta chi good p) :=
  (history theta L chi hUncountable hArrow good p).birth

/-- BEFORE is literally the constructed original union of all preceding AFTER slices. -/
theorem before_eq_family (p : HistoryIndex (P := P)) :
    before theta L chi hUncountable hArrow good p =
      familyBefore (fun j : Set.Iio p => after theta L chi hUncountable hArrow good j.1) := by
  exact congrArg Entry.before (history_eq theta L chi hUncountable hArrow good p)

/-- Every original BEFORE support is the same actual union of all earlier original supports. -/
theorem before_union (p : HistoryIndex (P := P)) (d : D) :
    (before theta L chi hUncountable hArrow good p).supports d =
      ⨆ j : Set.Iio p, (after theta L chi hUncountable hArrow good j.1).supports d := by
  rw [before_eq_family theta L chi hUncountable hArrow good p]
  exact familyBefore_support _ (historyBelowCompatible theta L chi hUncountable hArrow good p) d

/-- The next original label is genuinely captured by its internally constructed birth. -/
theorem captures (p : HistoryIndex (P := P)) :
    p.2 ∈ (after theta L chi hUncountable hArrow good p).supports p.1 := by
  let E := birth theta L chi hUncountable hArrow good p
  have h := E.seed_le p.1
  change seedFor theta chi good p.1 p.2 p.1 ≤ E.patch.supports p.1 at h
  rw [seedFor_same] at h
  have hp : p.2 ∈ (E.patch.supports p.1).1 := LowerSetColimits.memOfLE h le_rfl
  exact LowerSetColimits.memOfLE (E.patchInclusion.le p.1) hp

/-- The internally constructed history exhausts every original component-label carrier. -/
theorem exhausts (d : D) :
    (⨆ p : HistoryIndex (P := P),
      (after theta L chi hUncountable hArrow good p).supports d) = ⊤ := by
  apply top_unique
  intro a _
  exact LowerSet.mem_iSup_iff.2
    ⟨(⟨d, a⟩ : HistoryIndex (P := P)), captures theta L chi hUncountable hArrow good ⟨d, a⟩⟩

/-- Every original earlier AFTER has its actual whole inclusion into BEFORE. -/
abbrev earlierToBefore (j p : HistoryIndex (P := P)) (hjp : j < p) :=
  historyEarlierInclusion theta L chi hUncountable hArrow good j p hjp

/-- The actual full successor inclusion comes from the original union pushout. -/
abbrev beforeToAfter (p : HistoryIndex (P := P)) :=
  (birth theta L chi hUncountable hArrow good p).beforeInclusion

/-- The actual original diagram of all earlier AFTER slices under the unchanged source F. -/
abbrev beforeDiagram (p : HistoryIndex (P := P)) : Set.Iio p ⥤ Under F :=
  familyDiagram (fun j : Set.Iio p => after theta L chi hUncountable hArrow good j.1)
    (historyBelowCompatible theta L chi hUncountable hArrow good p)

/-- The actual BEFORE cocone has the literal BEFORE point and every original inclusion. -/
abbrev beforeCocone (p : HistoryIndex (P := P)) :
    Cocone (beforeDiagram theta L chi hUncountable hArrow good p) where
  pt := Under.mk (before theta L chi hUncountable hArrow good p).root
  ι :=
    { app j := Under.homMk
        (earlierToBefore theta L chi hUncountable hArrow good j.1 p j.2).toNatTrans
        (inclusion_root (earlierToBefore theta L chi hUncountable hArrow good j.1 p j.2))
      naturality i j h := by
        apply Under.UnderMorphism.ext
        apply NatTrans.ext
        funext d
        change ((L d).map _).right ≫ ((L d).map _).right =
          ((L d).map _).right ≫ 𝟙 _
        rw [Category.comp_id, ← Under.comp_right, (L d).map_comp] }

/-- Each original component BEFORE cocone uses the same chosen lower-colimit point. -/
abbrev beforeComponentCocone (p : HistoryIndex (P := P)) (d : D) :
    Cocone (OriginalSliceFilteredUnion.componentDiagram
      (fun j : Set.Iio p => after theta L chi hUncountable hArrow good j.1)
      (familyInclusion _ (historyBelowCompatible theta L chi hUncountable hArrow good p)) d)
    where
  pt := (L d).obj ((before theta L chi hUncountable hArrow good p).supports d)
  ι :=
    { app j := (L d).map
        ((earlierToBefore theta L chi hUncountable hArrow good j.1 p j.2).le d)
      naturality i j h := by
        change (L d).map _ ≫ (L d).map _ = (L d).map _ ≫ 𝟙 _
        rw [(L d).map_comp, Category.comp_id] }

/-- Original lower UPs construct the actual BEFORE component UP, including the empty case. -/
def beforeComponentIsColimit (p : HistoryIndex (P := P)) (d : D) :
    IsColimit (beforeComponentCocone theta L chi hUncountable hArrow good p d) := by
  classical
  by_cases hn : Nonempty (Set.Iio p)
  · letI : Nonempty (Set.Iio p) := hn
    refine IsColimit.ofIsoColimit
      ((L d).isColimitFilteredCocone (B := supportFunctor
        (fun j : Set.Iio p => after theta L chi hUncountable hArrow good j.1)
        (familyInclusion _
          (historyBelowCompatible theta L chi hUncountable hArrow good p)) d))
      (Cocone.ext ((L d).functor.mapIso
        (eqToIso (before_union theta L chi hUncountable hArrow good p d).symm)) ?_)
    intro j
    change (L d).map _ ≫ (L d).map _ = (L d).map _
    rw [(L d).map_comp]
  · letI : IsEmpty (Set.Iio p) := ⟨fun j => hn ⟨j⟩⟩
    have hi : IsInitial (beforeComponentCocone theta L chi hUncountable hArrow good p d).pt := by
      change IsInitial ((L d).obj ((before theta L chi hUncountable hArrow good p).supports d))
      rw [before_union theta L chi hUncountable hArrow good p d]
      simpa using (L d).isInitialObjBot
    exact
      { desc := fun t => hi.to t.pt
        fac := fun _ j => False.elim (hn ⟨j⟩)
        uniq := fun _ _ _ => hi.hom_ext _ _ }

/-- The complete original BEFORE UP is derived, with every original action and root square. -/
def beforeIsColimit (p : HistoryIndex (P := P)) :
    IsColimit (beforeCocone theta L chi hUncountable hArrow good p) := by
  classical
  by_cases hn : Nonempty (Set.Iio p)
  · letI : Nonempty (Set.Iio p) := hn
    letI : IsConnected (Set.Iio p) := IsFiltered.isConnected (Set.Iio p)
    apply isColimitOfReflects (Under.forget F)
    apply evaluationJointlyReflectsColimits
    intro d
    exact isColimitOfPreserves (Under.forget (F.obj d))
      (beforeComponentIsColimit theta L chi hUncountable hArrow good p d)
  · letI : IsEmpty (Set.Iio p) := ⟨fun j => hn ⟨j⟩⟩
    have he : ¬(Nonempty (Set.Iio p) ∧ Compatible
        (fun j : Set.Iio p => after theta L chi hUncountable hArrow good j.1)) :=
      fun h => hn h.1
    have hb : before theta L chi hUncountable hArrow good p =
        OriginalSliceFilteredUnion.empty (theta := theta) (L := L) := by
      rw [before_eq_family theta L chi hUncountable hArrow good p]
      unfold familyBefore
      rw [dite_eq_right he]
    have hi : IsInitial (beforeCocone theta L chi hUncountable hArrow good p).pt := by
      change IsInitial (Under.mk (before theta L chi hUncountable hArrow good p).root)
      rw [hb]
      exact emptyIsInitial (theta := theta) (L := L)
    exact
      { desc := fun t => hi.to t.pt
        fac := fun _ j => False.elim (hn ⟨j⟩)
        uniq := fun _ _ _ => hi.hom_ext _ _ }

/-- The entire actual original AFTER history is a diagram under the same original F. -/
abbrev afterDiagram : HistoryIndex (P := P) ⥤ Under F :=
  familyDiagram (after theta L chi hUncountable hArrow good)
    (historyCompatible theta L chi hUncountable hArrow good)

/-- The full original union is constructed from the internally proved compatible history. -/
abbrev whole : OriginalSlice theta L :=
  familyBefore (after theta L chi hUncountable hArrow good)

/-- Every whole original component support is exactly top, by actual label exhaustion. -/
theorem whole_support (d : D) :
    (whole theta L chi hUncountable hArrow good).supports d = ⊤ :=
  (familyBefore_support _ (historyCompatible theta L chi hUncountable hArrow good) d).trans
    (exhausts theta L chi hUncountable hArrow good d)

/-- The whole chosen original component has both actual original endpoint comparison maps. -/
def wholeComponentIso (d : D) :
    (L d).obj ((whole theta L chi hUncountable hArrow good).supports d) ≅ Under.mk (f.app d) :=
  (L d).functor.mapIso (eqToIso (whole_support theta L chi hUncountable hArrow good d)) ≪≫
    (theta.component d).tree.endpointIso (L d) ≪≫ (theta.component d).endpointIso

/-- The forward whole comparison is exactly the original whole lower endpoint leg. -/
theorem wholeComponentIso_hom (d : D) :
    (wholeComponentIso theta L chi hUncountable hArrow good d).hom =
      legUnder theta L d ((whole theta L chi hUncountable hArrow good).supports d) := by
  simp only [wholeComponentIso, Iso.trans_hom, Functor.mapIso_hom,
    legUnder, EndpointDiagramTransport.lowerLeg, Category.assoc]

/-- Both whole coefficient endpoint maps are obtained from the same original lower data. -/
abbrev wholeCoefficientIso (d : D) :
    (whole theta L chi hUncountable hArrow good).toFunctor.obj d ≅ G.obj d :=
  (Under.forget (F.obj d)).mapIso (wholeComponentIso theta L chi hUncountable hArrow good d)

/-- The coefficient endpoint comparison is the exact original lower-to-G function. -/
theorem wholeCoefficientIso_hom (d : D) :
    (wholeCoefficientIso theta L chi hUncountable hArrow good d).hom =
      leg theta L d ((whole theta L chi hUncountable hArrow good).supports d) :=
  congrArg Under.Hom.right (wholeComponentIso_hom theta L chi hUncountable hArrow good d)

/-- The full original whole endpoint isomorphism retains every original G action. -/
def wholeFunctorIso : (whole theta L chi hUncountable hArrow good).toFunctor ≅ G :=
  NatIso.ofComponents (wholeCoefficientIso theta L chi hUncountable hArrow good) (by
    intro d e g
    change (whole theta L chi hUncountable hArrow good).map g ≫
        (wholeCoefficientIso theta L chi hUncountable hArrow good e).hom =
      (wholeCoefficientIso theta L chi hUncountable hArrow good d).hom ≫ G.map g
    rw [wholeCoefficientIso_hom, wholeCoefficientIso_hom]
    exact (whole theta L chi hUncountable hArrow good).map_endpoint g)

/-- The full forward endpoint comparison is literally the original whole target transformation. -/
theorem wholeFunctorIso_hom : (wholeFunctorIso theta L chi hUncountable hArrow good).hom =
    (whole theta L chi hUncountable hArrow good).target := by
  apply NatTrans.ext
  funext d
  exact wholeCoefficientIso_hom theta L chi hUncountable hArrow good d

/-- The whole endpoint comparison is an isomorphism under the unchanged original source F. -/
def wholeUnderIso : Under.mk (whole theta L chi hUncountable hArrow good).root ≅ Under.mk f :=
  Under.isoMk (wholeFunctorIso theta L chi hUncountable hArrow good)
    (by
      change (whole theta L chi hUncountable hArrow good).root ≫
        (wholeFunctorIso theta L chi hUncountable hArrow good).hom = f
      rw [wholeFunctorIso_hom]
      exact OriginalSlice.factor (whole theta L chi hUncountable hArrow good))

/-- The endpoint cocone has the literal original arrow f and all original AFTER target legs. -/
abbrev endpointCocone : Cocone (afterDiagram theta L chi hUncountable hArrow good) where
  pt := Under.mk f
  ι :=
    { app p := Under.homMk (after theta L chi hUncountable hArrow good p).target
        (OriginalSlice.factor (after theta L chi hUncountable hArrow good p))
      naturality i j h := by
        apply Under.UnderMorphism.ext
        apply NatTrans.ext
        funext d
        change ((L d).map _).right ≫
            leg theta L d ((after theta L chi hUncountable hArrow good j).supports d) =
          leg theta L d ((after theta L chi hUncountable hArrow good i).supports d) ≫ 𝟙 _
        rw [Category.comp_id]
        exact inclusion_leg theta L d _ }

/-- Original lower exhaustion constructs the whole endpoint UP at the literal original f. -/
def endpointIsColimit : IsColimit (endpointCocone theta L chi hUncountable hArrow good) := by
  refine IsColimit.ofIsoColimit
    (familyBeforeIsColimit (after theta L chi hUncountable hArrow good)
      (historyCompatible theta L chi hUncountable hArrow good))
    (Cocone.ext (wholeUnderIso theta L chi hUncountable hArrow good) ?_)
  intro p
  apply Under.UnderMorphism.ext
  apply NatTrans.ext
  funext d
  change ((L d).map _).right ≫
      (wholeFunctorIso theta L chi hUncountable hArrow good).hom.app d =
    leg theta L d ((after theta L chi hUncountable hArrow good p).supports d)
  rw [wholeFunctorIso_hom]
  exact inclusion_leg theta L d _

section ContinuousPresentation

open CompactRootBaseChange

attribute [local instance] constructionIndexWellFounded constructionIndexSuccOrder

/-- All lower restrictions of the actual AFTER history use their actual original slice unions. -/
def lowerHistoryData : LowerSetColimitData (afterDiagram theta L chi hUncountable hArrow good) where
  cocone B := familyBeforeCocone
    (fun p : B => after theta L chi hUncountable hArrow good p.1)
    (fun i j h => historyCompatible theta L chi hUncountable hArrow good i.1 j.1 h)
  isColimit B := familyBeforeIsColimit
    (fun p : B => after theta L chi hUncountable hArrow good p.1)
    (fun i j h => historyCompatible theta L chi hUncountable hArrow good i.1 j.1 h)

/-- The actual continuous prefixes are lower sets of the same original birth-label carrier. -/
abbrev continuousPrefixFunctor :
    ConstructionIndex (HistoryIndex (P := P)) ⥤ LowerSet (HistoryIndex (P := P)) :=
  originalPrefix_mono.functor

/-- Every continuous stage is the actual chosen original union under the original source F. -/
abbrev continuousDiagramUnder : ConstructionIndex (HistoryIndex (P := P)) ⥤ Under F :=
  continuousPrefixFunctor (P := P) ⋙
    (lowerHistoryData theta L chi hUncountable hArrow good).functor

/-- The whole continuous diagram retains all original coefficient functor actions. -/
abbrev continuousDiagram : ConstructionIndex (HistoryIndex (P := P)) ⥤ (D ⥤ C) :=
  continuousDiagramUnder theta L chi hUncountable hArrow good ⋙ Under.forget F

/-- These are the actual strict-prefix lower sets used at each limit stage. -/
abbrev continuousLimitPrefixes (gamma : ConstructionIndex (HistoryIndex (P := P))) :
    Set.Iio gamma ⥤ LowerSet (HistoryIndex (P := P)) :=
  (Set.principalSegIio gamma).monotone.functor ⋙ continuousPrefixFunctor (P := P)

omit [Category D] [∀ d, PartialOrder (P d)] in
/-- A genuine limit prefix is precisely the union of its actual earlier original prefixes. -/
theorem continuousLimitUnion (gamma : ConstructionIndex (HistoryIndex (P := P)))
    (hgamma : Order.IsSuccLimit gamma) :
    LowerSetColimitData.filteredUnion (continuousLimitPrefixes (P := P) gamma) =
      originalPrefix gamma := by
  ext p
  change p ∈ (⨆ delta : Set.Iio gamma, originalPrefix delta.1) ↔ p ∈ originalPrefix gamma
  rw [LowerSet.mem_iSup_iff]
  exact (originalPrefix_limit_membership gamma hgamma p).symm

/-- The genuine original lower-union data proves the continuous limit UP under original F. -/
def continuousLimitIsColimitUnder (gamma : ConstructionIndex (HistoryIndex (P := P)))
    (hgamma : Order.IsSuccLimit gamma) :
    IsColimit ((Set.principalSegIio gamma).cocone
      (continuousDiagramUnder theta L chi hUncountable hArrow good)) := by
  letI : Nonempty (Set.Iio gamma) := ⟨⟨⊥, hgamma.bot_lt⟩⟩
  let M := lowerHistoryData theta L chi hUncountable hArrow good
  let B := continuousLimitPrefixes (P := P) gamma
  let e : M.obj (LowerSetColimitData.filteredUnion B) ≅ M.obj (originalPrefix gamma) :=
    M.functor.mapIso (eqToIso (continuousLimitUnion gamma hgamma))
  exact IsColimit.ofIsoColimit (M.isColimitFilteredCocone (B := B)) (Cocone.ext e (by
    intro delta
    change M.map _ ≫ M.map _ = M.map _
    rw [M.map_comp]))

/-- The actual whole original coefficient diagram is well-order continuous. -/
theorem continuousDiagram_isWellOrderContinuous :
    (continuousDiagram theta L chi hUncountable hArrow good).IsWellOrderContinuous where
  nonempty_isColimit gamma hgamma := by
    let : Nonempty (Set.Iio gamma) := ⟨⟨⊥, hgamma.bot_lt⟩⟩
    let : IsConnected (Set.Iio gamma) := IsFiltered.isConnected (Set.Iio gamma)
    exact ⟨isColimitOfPreserves (Under.forget F)
      (continuousLimitIsColimitUnder theta L chi hUncountable hArrow good gamma hgamma)⟩

/-- The actual initial stage compares with the unchanged original identity source under F. -/
def continuousBotIsoUnder :
    (continuousDiagramUnder theta L chi hUncountable hArrow good).obj ⊥ ≅ Under.mk (𝟙 F) :=
  (lowerHistoryData theta L chi hUncountable hArrow good).functor.mapIso
      (eqToIso (originalPrefix_bot (P := HistoryIndex (P := P)))) ≪≫
    (lowerHistoryData theta L chi hUncountable hArrow good).isInitialObjBot.uniqueUpToIso
      Under.mkIdInitial

/-- The whole original lower cocone and actual endpoint UP construct both original top maps. -/
def lowerHistoryTopIso :
    (lowerHistoryData theta L chi hUncountable hArrow good).obj ⊤ ≅ Under.mk f := by
  let M := lowerHistoryData theta L chi hUncountable hArrow good
  exact M.isColimitFullCocone.coconePointUniqueUpToIso
    (endpointIsColimit theta L chi hUncountable hArrow good)

/-- The actual final continuous stage compares with the literal original f under original F. -/
def continuousTopIsoUnder :
    (continuousDiagramUnder theta L chi hUncountable hArrow good).obj ⊤ ≅ Under.mk f :=
  (lowerHistoryData theta L chi hUncountable hArrow good).functor.mapIso
    (eqToIso (originalPrefix_top (P := HistoryIndex (P := P)))) ≪≫
      lowerHistoryTopIso theta L chi hUncountable hArrow good

/-- Both original source maps in the coefficient functor category. -/
abbrev continuousBotIso :
    (continuousDiagram theta L chi hUncountable hArrow good).obj ⊥ ≅ F :=
  (Under.forget F).mapIso (continuousBotIsoUnder theta L chi hUncountable hArrow good)

/-- Both original target maps in the coefficient functor category. -/
abbrev continuousTopIso :
    (continuousDiagram theta L chi hUncountable hArrow good).obj ⊤ ≅ G :=
  (Under.forget F).mapIso (continuousTopIsoUnder theta L chi hUncountable hArrow good)

/-- Every continuous endpoint leg retains the actual original chosen stage comparison. -/
def continuousEndpoint : continuousDiagram theta L chi hUncountable hArrow good ⟶
    (Functor.const _).obj G where
  app gamma := (continuousDiagram theta L chi hUncountable hArrow good).map (homOfLE le_top) ≫
    (continuousTopIso theta L chi hUncountable hArrow good).hom
  naturality gamma delta h := by
    change (continuousDiagram theta L chi hUncountable hArrow good).map h ≫
        ((continuousDiagram theta L chi hUncountable hArrow good).map (homOfLE le_top) ≫
          (continuousTopIso theta L chi hUncountable hArrow good).hom) =
      ((continuousDiagram theta L chi hUncountable hArrow good).map (homOfLE le_top) ≫
        (continuousTopIso theta L chi hUncountable hArrow good).hom) ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp_assoc]
    exact congrArg (fun k => (continuousDiagram theta L chi hUncountable hArrow good).map k ≫
      (continuousTopIso theta L chi hUncountable hArrow good).hom) (Subsingleton.elim _ _)

/-- The genuine final stage proves the continuous whole original endpoint colimit UP. -/
def continuousEndpointIsColimit :
    IsColimit (Cocone.mk G (continuousEndpoint theta L chi hUncountable hArrow good)) :=
  IsColimit.ofIsoColimit
    (colimitOfDiagramTerminal isTerminalTop
      (continuousDiagram theta L chi hUncountable hArrow good))
    (Cocone.ext (continuousTopIso theta L chi hUncountable hArrow good) (by intro gamma; rfl))

/-- The complete continuous composite is exactly the unchanged original f, with source identity. -/
theorem continuous_root_endpoint :
    (continuousBotIso theta L chi hUncountable hArrow good).inv ≫
      (continuousEndpoint theta L chi hUncountable hArrow good).app ⊥ = f := by
  let m : Under.mk (𝟙 F) ⟶ Under.mk f :=
    (continuousBotIsoUnder theta L chi hUncountable hArrow good).inv ≫
      (continuousDiagramUnder theta L chi hUncountable hArrow good).map (homOfLE bot_le) ≫
        (continuousTopIsoUnder theta L chi hUncountable hArrow good).hom
  simpa only [m, continuousBotIso, continuousTopIso, continuousEndpoint, continuousDiagram,
    Functor.mapIso_inv, Functor.mapIso_hom, Functor.comp_map, Under.forget_map,
    Under.comp_right, Under.mk_hom, Category.id_comp] using Under.w m

/-- Produce the original continuous transfinite presentation from the real birth history. -/
def continuousPresentation : TransfiniteCompositionOfShape
    (ConstructionIndex (HistoryIndex (P := P))) f where
  F := continuousDiagram theta L chi hUncountable hArrow good
  isoBot := continuousBotIso theta L chi hUncountable hArrow good
  isWellOrderContinuous :=
    continuousDiagram_isWellOrderContinuous theta L chi hUncountable hArrow good
  incl := continuousEndpoint theta L chi hUncountable hArrow good
  isColimit := continuousEndpointIsColimit theta L chi hUncountable hArrow good
  fac := continuous_root_endpoint theta L chi hUncountable hArrow good

omit [Category D] [∀ d, PartialOrder (P d)] in
/-- The label stage is exactly the actual original strict predecessor set in the chosen history. -/
theorem continuousPrefix_label (p : HistoryIndex (P := P)) :
    originalPrefix (constructionLabel p) = LowerSet.Iio p := by
  ext j
  constructor
  · intro hj
    by_contra hn
    have hle : p ≤ j := le_of_not_gt hn
    exact (not_lt_of_ge (constructionLabel_strictMono.monotone hle)) hj
  · exact fun hj => constructionLabel_strictMono hj

omit [Category D] [∀ d, PartialOrder (P d)] in
/-- The successor label stage is the same actual original non-strict predecessor set. -/
theorem continuousPrefix_succ_label (p : HistoryIndex (P := P)) :
    originalPrefix (Order.succ (constructionLabel p)) = LowerSet.Iic p := by
  rw [originalPrefix_succ_label, continuousPrefix_label]
  apply sup_eq_right.mpr
  intro j hj
  change j ≤ p
  exact (show j < p from hj).le

/-- The actual strict lower-history colimit compares with the already proved original BEFORE UP. -/
def lowerHistoryBeforeIso (p : HistoryIndex (P := P)) :
    (lowerHistoryData theta L chi hUncountable hArrow good).obj (LowerSet.Iio p) ≅
      Under.mk (before theta L chi hUncountable hArrow good p).root := by
  let M := lowerHistoryData theta L chi hUncountable hArrow good
  exact (M.isColimit (LowerSet.Iio p)).coconePointUniqueUpToIso
    (beforeIsColimit theta L chi hUncountable hArrow good p)

/-- Every original earlier leg survives the actual BEFORE comparison. -/
@[reassoc]
theorem lowerHistoryBeforeIso_fac (p : HistoryIndex (P := P)) (j : Set.Iio p) :
    (lowerHistoryData theta L chi hUncountable hArrow good).ι (LowerSet.Iio p) j ≫
      (lowerHistoryBeforeIso theta L chi hUncountable hArrow good p).hom =
        (beforeCocone theta L chi hUncountable hArrow good p).ι.app j :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((lowerHistoryData theta L chi hUncountable hArrow good).isColimit (LowerSet.Iio p))
    (beforeIsColimit theta L chi hUncountable hArrow good p) j

/-- Both original source maps identify the native label stage with the actual BEFORE. -/
def continuousBirthSourceIsoUnder (p : HistoryIndex (P := P)) :
    (continuousDiagramUnder theta L chi hUncountable hArrow good).obj (constructionLabel p) ≅
      Under.mk (before theta L chi hUncountable hArrow good p).root :=
  (lowerHistoryData theta L chi hUncountable hArrow good).functor.mapIso
    (eqToIso (continuousPrefix_label p)) ≪≫
      lowerHistoryBeforeIso theta L chi hUncountable hArrow good p

/-- Both original target maps identify the native successor stage with the actual AFTER. -/
def continuousBirthTargetIsoUnder (p : HistoryIndex (P := P)) :
    (continuousDiagramUnder theta L chi hUncountable hArrow good).obj
        (Order.succ (constructionLabel p)) ≅
      Under.mk (after theta L chi hUncountable hArrow good p).root :=
  (lowerHistoryData theta L chi hUncountable hArrow good).functor.mapIso
    (eqToIso (continuousPrefix_succ_label p)) ≪≫
      (lowerHistoryData theta L chi hUncountable hArrow good).principalIso p

/-- The actual birth inclusion is a complete original morphism under the unchanged source F. -/
def beforeToAfterUnder (p : HistoryIndex (P := P)) :
    Under.mk (before theta L chi hUncountable hArrow good p).root ⟶
      Under.mk (after theta L chi hUncountable hArrow good p).root :=
  Under.homMk (beforeToAfter theta L chi hUncountable hArrow good p).toNatTrans
    (inclusion_root (beforeToAfter theta L chi hUncountable hArrow good p))

/-- The native successor square is proved from every actual earlier original cocone leg. -/
theorem continuousBirthSquareUnder (p : HistoryIndex (P := P)) :
    (continuousBirthSourceIsoUnder theta L chi hUncountable hArrow good p).hom ≫
        beforeToAfterUnder theta L chi hUncountable hArrow good p =
      (continuousDiagramUnder theta L chi hUncountable hArrow good).map
        (homOfLE (Order.le_succ (constructionLabel p))) ≫
          (continuousBirthTargetIsoUnder theta L chi hUncountable hArrow good p).hom := by
  let M := lowerHistoryData theta L chi hUncountable hArrow good
  let B := originalPrefix (constructionLabel p)
  let hB : B ≤ LowerSet.Iio p := (continuousPrefix_label p).le
  let hD : originalPrefix (Order.succ (constructionLabel p)) ≤ LowerSet.Iic p :=
    (continuousPrefix_succ_label p).le
  let hStep : B ≤ originalPrefix (Order.succ (constructionLabel p)) :=
    originalPrefix_mono (Order.le_succ (constructionLabel p))
  let u : Under.mk (before theta L chi hUncountable hArrow good p).root ⟶
      Under.mk (after theta L chi hUncountable hArrow good p).root :=
    beforeToAfterUnder theta L chi hUncountable hArrow good p
  apply (M.isColimit B).hom_ext
  intro j
  change M.ι B j ≫ ((M.map hB ≫
      (lowerHistoryBeforeIso theta L chi hUncountable hArrow good p).hom) ≫ u) =
    M.ι B j ≫ (M.map hStep ≫
      (M.map hD ≫ (M.principalIso p).hom))
  rw [← Category.assoc, ← Category.assoc, M.ι_map hB j, Category.assoc,
    lowerHistoryBeforeIso_fac_assoc theta L chi hUncountable hArrow good p]
  conv_rhs =>
    rw [← Category.assoc, M.ι_map, ← Category.assoc, M.ι_map, M.ι_principalIso_hom]
  apply Under.UnderMorphism.ext
  apply NatTrans.ext
  funext d
  change ((L d).map
      ((earlierToBefore theta L chi hUncountable hArrow good j.1 p
        (LowerSetColimits.memOfLE hB j.2)).le d)).right ≫
      ((L d).map ((beforeToAfter theta L chi hUncountable hArrow good p).le d)).right =
    ((L d).map _).right
  rw [← Under.comp_right, (L d).map_comp]

/-- The full native successor Arrow retains both actual original BEFORE/AFTER maps. -/
def continuousBirthArrowIso (p : HistoryIndex (P := P)) :
    Arrow.mk ((continuousDiagram theta L chi hUncountable hArrow good).map
      (homOfLE (Order.le_succ (constructionLabel p)))) ≅
        Arrow.mk (beforeToAfter theta L chi hUncountable hArrow good p).toNatTrans :=
  Arrow.isoMk
    ((Under.forget F).mapIso
      (continuousBirthSourceIsoUnder theta L chi hUncountable hArrow good p))
    ((Under.forget F).mapIso
      (continuousBirthTargetIsoUnder theta L chi hUncountable hArrow good p))
    (congrArg Under.Hom.right
      (continuousBirthSquareUnder theta L chi hUncountable hArrow good p))

/-- The extra initial transition has the same empty original support and is an isomorphism. -/
theorem continuousBotMapIsIso :
    IsIso ((continuousDiagram theta L chi hUncountable hArrow good).map
      (homOfLE (Order.le_succ (⊥ : ConstructionIndex (HistoryIndex (P := P)))))) := by
  let M := lowerHistoryData theta L chi hUncountable hArrow good
  have e : originalPrefix (⊥ : ConstructionIndex (HistoryIndex (P := P))) =
      originalPrefix (Order.succ ⊥) := originalPrefix_bot.trans originalPrefix_succ_bot.symm
  have hm : homOfLE (originalPrefix_mono
      (Order.le_succ (⊥ : ConstructionIndex (HistoryIndex (P := P))))) = eqToHom e :=
    Subsingleton.elim _ _
  change IsIso ((Under.forget F).map (M.functor.map (homOfLE
    (originalPrefix_mono (Order.le_succ (⊥ : ConstructionIndex (HistoryIndex (P := P))))))))
  rw [hm]
  change IsIso (((Under.forget F).mapIso (M.functor.mapIso (eqToIso e))).hom)
  infer_instance

end ContinuousPresentation

end CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration
