/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Morphism.GraphHom
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence

/-!
# Underlying-graph criterion for triequivalences

This file packages local biequivalence and triessential surjectivity for a `GraphHom`.
These are the usual equivalence conditions on an already coherent trihomomorphism,
but `GraphHom` has no unit comparison, composition comparison, or coherence axioms.
Accordingly, the predicate here is explicitly named as an underlying-graph criterion;
it must not be presented as a property of tricategory morphisms.

The honest predicate for a full trihomomorphism is
`Tricategory.IsTriequivalence` in
`Morphism/Equivalence/Triequivalence`, definitionally backed by the criterion below
applied to the underlying graph map. That module re-exports this one, so existing
consumers of the graph-only declarations keep working through `Triequivalence`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

namespace TricategoryStruct

variable {B : Type u₁} [TricategoryStruct.{x₁, w₁, v₁, u₁} B]

/-- Gurski Definition 4.4.1(2). A specified biequivalence in a tricategory:
a pair of 1-cells with specified equivalences between composites and identities
in the hom-bicategories. -/
structure SpecifiedBiequivalence (a b : B) where
  hom : a ⟶ b
  inv : b ⟶ a
  homInv : Bicategory.SpecifiedEquivalence (hom ≫ inv) (𝟙 a)
  invHom : Bicategory.SpecifiedEquivalence (inv ≫ hom) (𝟙 b)

/-- Gurski Definition 4.4.1(1). A 1-cell is an internal biequivalence when it
has a pseudo-inverse up to equivalence in the hom-bicategories. -/
def IsInternalBiequivalence {a b : B} (f : a ⟶ b) : Prop :=
  ∃ g : b ⟶ a, Bicategory.IsEquivalent (f ≫ g) (𝟙 a) ∧
    Bicategory.IsEquivalent (g ≫ f) (𝟙 b)

/-- Two objects are internally biequivalent when some 1-cell between them is
an internal biequivalence. Terminology from Gurski Definition 4.4.3. -/
def IsInternallyBiequivalent (a b : B) : Prop := ∃ f : a ⟶ b, IsInternalBiequivalence f

namespace SpecifiedBiequivalence

variable {a b : B}

/-- Remark 4.4.2 forward: the 1-cell of a specified biequivalence is internal. -/
theorem isInternalBiequivalence (e : SpecifiedBiequivalence a b) :
    IsInternalBiequivalence e.hom :=
  ⟨e.inv, .ofSpecified e.homInv, .ofSpecified e.invHom⟩

/-- Remark 4.4.2 strengthening: specified biequivalence may be taken adjoint. -/
def adjointify (e : SpecifiedBiequivalence a b) : SpecifiedBiequivalence a b where
  hom := e.hom
  inv := e.inv
  homInv := e.homInv.adjointify.toSpecified
  invHom := e.invHom.adjointify.toSpecified

@[simp] lemma adjointify_hom (e : SpecifiedBiequivalence a b) :
    e.adjointify.hom = e.hom := rfl
@[simp] lemma adjointify_inv (e : SpecifiedBiequivalence a b) :
    e.adjointify.inv = e.inv := rfl
@[simp] lemma adjointify_homInv_hom (e : SpecifiedBiequivalence a b) :
    e.adjointify.homInv.hom = e.homInv.hom := rfl
@[simp] lemma adjointify_invHom_hom (e : SpecifiedBiequivalence a b) :
    e.adjointify.invHom.hom = e.invHom.hom := rfl

end SpecifiedBiequivalence

/-- Remark 4.4.2 converse: internal biequivalence arises from specified one. -/
theorem IsInternalBiequivalence.exists_specified {a b : B} {f : a ⟶ b}
    (h : IsInternalBiequivalence f) :
    ∃ e : SpecifiedBiequivalence a b, e.hom = f := by
  obtain ⟨g, ⟨hfg⟩, ⟨hgf⟩⟩ := h
  exact ⟨⟨f, g, hfg.toSpecified, hgf.toSpecified⟩, rfl⟩

/-- Pseudo-inverse of internal biequivalence is internal. -/
theorem IsInternalBiequivalence.symm {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (hfg : Bicategory.IsEquivalent (f ≫ g) (𝟙 a))
    (hgf : Bicategory.IsEquivalent (g ≫ f) (𝟙 b)) :
    IsInternalBiequivalence g := ⟨f, hgf, hfg⟩

theorem IsInternallyBiequivalent.symm {a b : B}
    (h : IsInternallyBiequivalent a b) : IsInternallyBiequivalent b a := by
  obtain ⟨f, g, hfg, hgf⟩ := h
  exact ⟨g, IsInternalBiequivalence.symm hfg hgf⟩

end TricategoryStruct

namespace TricategoryData

open TricategoryStruct

variable {B : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} B]

/-- Left unitor as equivalence in hom-bicategory. -/
def lUnitEquiv {a b : B} (f : a ⟶ b) : (𝟙 a ≫ f) ≌ f :=
  Bicategory.Equivalence.appEquiv (leftUnitor (a := a) (b := b)) f

@[simp] lemma lUnitEquiv_hom {a b : B} (f : a ⟶ b) :
    (lUnitEquiv f).hom = lUnit₂ f := rfl

/-- Right unitor as equivalence. -/
def rUnitEquiv {a b : B} (f : a ⟶ b) : (f ≫ 𝟙 b) ≌ f :=
  Bicategory.Equivalence.appEquiv (rightUnitor (a := a) (b := b)) f

@[simp] lemma rUnitEquiv_hom {a b : B} (f : a ⟶ b) :
    (rUnitEquiv f).hom = rUnit₂ f := rfl

/-- Associator as equivalence. -/
def assocEquiv {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((f ≫ g) ≫ h) ≌ (f ≫ (g ≫ h)) :=
  Bicategory.Equivalence.appEquiv
    (associator (a := a) (b := b) (c := c) (d := d)) (f, g, h)

@[simp] lemma assocEquiv_hom {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (assocEquiv f g h).hom = assoc₂ f g h := rfl

/-- Whiskering equivalence on left preserves `IsEquivalent`. -/
theorem isEquivalent_whiskerLeft {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (e : Bicategory.IsEquivalent g h) :
    Bicategory.IsEquivalent (f ≫ g) (f ≫ h) :=
  Pseudofunctor.isEquivalent_map comp'
    (⟨((Bicategory.SpecifiedEquivalence.id f).prod e.some.toSpecified).adjointify⟩ :
      Bicategory.IsEquivalent ((f, g) : (a ⟶ b) × (b ⟶ c)) (f, h))

/-- Whiskering equivalence on right preserves `IsEquivalent`. -/
theorem isEquivalent_whiskerRight {a b c : B} {f g : a ⟶ b}
    (e : Bicategory.IsEquivalent f g) (h : b ⟶ c) :
    Bicategory.IsEquivalent (f ≫ h) (g ≫ h) :=
  Pseudofunctor.isEquivalent_map comp'
    (⟨(e.some.toSpecified.prod (Bicategory.SpecifiedEquivalence.id h)).adjointify⟩ :
      Bicategory.IsEquivalent ((f, h) : (a ⟶ b) × (b ⟶ c)) (g, h))

/-- Identity is internal biequivalence. -/
theorem isInternalBiequivalence_id (a : B) : IsInternalBiequivalence (𝟙 a) :=
  ⟨𝟙 a, ⟨lUnitEquiv (𝟙 a)⟩, ⟨lUnitEquiv (𝟙 a)⟩⟩

theorem isInternallyBiequivalent_refl (a : B) : IsInternallyBiequivalent a a :=
  ⟨𝟙 a, isInternalBiequivalence_id a⟩

/-- Composite of internal biequivalences is internal. -/
theorem IsInternalBiequivalence.comp {a b c : B} {f : a ⟶ b} {f' : b ⟶ c}
    (hf : IsInternalBiequivalence f) (hf' : IsInternalBiequivalence f') :
    IsInternalBiequivalence (f ≫ f') := by
  obtain ⟨g, hfg, hgf⟩ := hf
  obtain ⟨g', hf'g', hg'f'⟩ := hf'
  refine ⟨g' ≫ g, ?_, ?_⟩
  · refine Bicategory.IsEquivalent.trans ⟨assocEquiv f f' (g' ≫ g)⟩ ?_
    refine Bicategory.IsEquivalent.trans (isEquivalent_whiskerLeft f
      (⟨(assocEquiv f' g' g).symm⟩ : Bicategory.IsEquivalent _ _)) ?_
    refine Bicategory.IsEquivalent.trans
      (isEquivalent_whiskerLeft f (isEquivalent_whiskerRight hf'g' g)) ?_
    exact Bicategory.IsEquivalent.trans (isEquivalent_whiskerLeft f ⟨lUnitEquiv g⟩) hfg
  · refine Bicategory.IsEquivalent.trans ⟨assocEquiv g' g (f ≫ f')⟩ ?_
    refine Bicategory.IsEquivalent.trans (isEquivalent_whiskerLeft g'
      (⟨(assocEquiv g f f').symm⟩ : Bicategory.IsEquivalent _ _)) ?_
    refine Bicategory.IsEquivalent.trans
      (isEquivalent_whiskerLeft g' (isEquivalent_whiskerRight hgf f')) ?_
    exact Bicategory.IsEquivalent.trans (isEquivalent_whiskerLeft g' ⟨lUnitEquiv f'⟩) hg'f'

theorem IsInternallyBiequivalent.trans {a b c : B}
    (h : IsInternallyBiequivalent a b) (k : IsInternallyBiequivalent b c) :
    IsInternallyBiequivalent a c := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := k
  exact ⟨f ≫ f', IsInternalBiequivalence.comp hf hf'⟩

/-- Internal biequivalence is equivalence relation on objects. -/
theorem equivalence_isInternallyBiequivalent :
    _root_.Equivalence (IsInternallyBiequivalent (B := B)) where
  refl := isInternallyBiequivalent_refl
  symm := IsInternallyBiequivalent.symm
  trans := IsInternallyBiequivalent.trans

end TricategoryData

namespace Tricategory

open TricategoryStruct TricategoryData

variable {S : Type u₁} [TricategoryStruct.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryStruct.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryStruct.{x₃, w₃, v₃, u₃} U]

/-- Gurski Definition 4.4.3. Triessential surjectivity. -/
def IsTriessentiallySurjective (F : GraphHom S T) : Prop :=
  ∀ y : T, ∃ a : S, IsInternallyBiequivalent (F.obj a) y

/-- The local-biequivalence and triessential-surjectivity criterion on a `GraphHom`.

For a coherent trihomomorphism, these are the equivalence conditions in Gurski
Definition 4.4.4. They do not by themselves supply trihomomorphism coherence. -/
structure IsUnderlyingGraphTriequivalenceCriterion (F : GraphHom S T) : Prop where
  localBiequivalence : ∀ a b : S, (F.homPf a b).IsBiequivalence
  triessSurj : IsTriessentiallySurjective F

/-- Five-obligation characterisation of the underlying-graph criterion:
four local obligations together with triessential surjectivity. -/
theorem isUnderlyingGraphTriequivalenceCriterion_iff (F : GraphHom S T) :
    IsUnderlyingGraphTriequivalenceCriterion F ↔
      ((∀ a b : S, (F.homPf a b).IsLocallyFull) ∧
        (∀ a b : S, (F.homPf a b).IsLocallyFaithful) ∧
        (∀ a b : S, (F.homPf a b).IsLocallyEssSurj) ∧
        (∀ a b : S, (F.homPf a b).IsBiessentiallySurjective)) ∧
      IsTriessentiallySurjective F := by
  constructor
  · intro h
    refine ⟨⟨fun a b => ((h.localBiequivalence a b).isLocalBiequivalence).locallyFull,
      fun a b => ((h.localBiequivalence a b).isLocalBiequivalence).locallyFaithful,
      fun a b => ((h.localBiequivalence a b).isLocalBiequivalence).locallyEssSurj,
      fun a b => (h.localBiequivalence a b).biessSurj⟩, h.triessSurj⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hs⟩
    exact ⟨fun a b =>
        Pseudofunctor.IsLocalBiequivalence.isBiequivalence
          { locallyFull := h1 a b, locallyFaithful := h2 a b, locallyEssSurj := h3 a b }
          (h4 a b), hs⟩

/-- Five-obligation constructor for the underlying-graph criterion:
four local obligations together with triessential surjectivity. -/
theorem IsUnderlyingGraphTriequivalenceCriterion.mkOfObligations {F : GraphHom S T}
    (full : ∀ a b : S, (F.homPf a b).IsLocallyFull)
    (faithful : ∀ a b : S, (F.homPf a b).IsLocallyFaithful)
    (essSurj : ∀ a b : S, (F.homPf a b).IsLocallyEssSurj)
    (biessSurj : ∀ a b : S, (F.homPf a b).IsBiessentiallySurjective)
    (triessSurj : IsTriessentiallySurjective F) :
    IsUnderlyingGraphTriequivalenceCriterion F :=
  (isUnderlyingGraphTriequivalenceCriterion_iff F).2
    ⟨⟨full, faithful, essSurj, biessSurj⟩, triessSurj⟩

/-- Composition of underlying-graph criteria when the first map is surjective on objects. -/
theorem isUnderlyingGraphTriequivalenceCriterion_comp_of_surjective
    {F : GraphHom S T} {G : GraphHom T U}
    (hF : IsUnderlyingGraphTriequivalenceCriterion F)
    (hG : IsUnderlyingGraphTriequivalenceCriterion G)
    (hobj : Function.Surjective F.obj) :
    IsUnderlyingGraphTriequivalenceCriterion (F.comp G) where
  localBiequivalence a b := (hF.localBiequivalence a b).comp (hG.localBiequivalence _ _)
  triessSurj z := by
    obtain ⟨y, hy⟩ := hG.triessSurj z
    obtain ⟨a, rfl⟩ := hobj y
    exact ⟨a, hy⟩

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]

theorem isTriessentiallySurjective_id :
    IsTriessentiallySurjective (GraphHom.id (S := S)) :=
  fun y => ⟨y, isInternallyBiequivalent_refl y⟩

/-- The identity graph map satisfies the underlying-graph criterion. -/
theorem isUnderlyingGraphTriequivalenceCriterion_id :
    IsUnderlyingGraphTriequivalenceCriterion (GraphHom.id (S := S)) where
  localBiequivalence _ _ := Pseudofunctor.isBiequivalence_id
  triessSurj := isTriessentiallySurjective_id

end Tricategory

end CategoryTheory
