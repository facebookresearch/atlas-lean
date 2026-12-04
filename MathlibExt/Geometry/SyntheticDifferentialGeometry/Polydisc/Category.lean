/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Polydisc.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Regular-map categories of polydisc bodies

The continuous body category is a native induced category of topological spaces. Regular maps
form its native induced wide subcategory, using identity and composition closure of a chosen
predicate. Constants and coordinate products are separate optional interfaces, so category
formation requires neither locality nor inverse regularity, and terminal and binary-product
constructions require only their respective closure laws.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace SyntheticDifferentialGeometry.Polydisc

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- A regularity predicate on polydisc point maps containing identities and closed under
`(g,f) ↦ g ∘ f`, with every selected map continuous. -/
class MapClass (𝕜 : Type u) [NontriviallyNormedField 𝕜] where
  /-- The selected point maps. -/
  IsMap : {P Q : Polydisc 𝕜} → (P.toOpen → Q.toOpen) → Prop
  /-- Each identity belongs to the predicate. -/
  id_mem : ∀ P, IsMap (fun x : (P : Polydisc 𝕜).toOpen ↦ x)
  /-- The composite of two selected maps is selected. -/
  comp_mem : ∀ {P Q R : Polydisc 𝕜} {f : P.toOpen → Q.toOpen}
    {g : Q.toOpen → R.toOpen}, IsMap f → IsMap g → IsMap (g ∘ f)
  /-- Every selected point map is continuous. -/
  continuous : ∀ {P Q : Polydisc 𝕜} {f : P.toOpen → Q.toOpen}, IsMap f → Continuous f

/-- The native category induced from `TopCat` on polydisc objects via their open bodies.
Its morphisms are all continuous maps between those bodies. -/
abbrev ContinuousBodyCategory (𝕜 : Type u) [NontriviallyNormedField 𝕜] :=
  InducedCategory TopCat (fun P : Polydisc 𝕜 ↦ TopCat.of P.toOpen)

variable [MapClass 𝕜]

/-- The native morphism property on continuous body maps given by `MapClass.IsMap` on their
point functions. -/
def regularMapProperty : MorphismProperty (ContinuousBodyCategory 𝕜) :=
  fun P Q f ↦ MapClass.IsMap (𝕜 := 𝕜) (P := P) (Q := Q) (fun x ↦ f.hom x)

instance : (regularMapProperty (𝕜 := 𝕜)).IsMultiplicative where
  id_mem P := MapClass.id_mem P
  comp_mem f g hf hg :=
    MapClass.comp_mem (f := fun x ↦ f.hom x) (g := fun x ↦ g.hom x) hf hg

instance : Category (Polydisc 𝕜) :=
  inferInstanceAs (Category (InducedWideCategory (ContinuousBodyCategory 𝕜)
    (fun P : Polydisc 𝕜 ↦ P) (regularMapProperty (𝕜 := 𝕜))))

instance {P Q : Polydisc 𝕜} : FunLike (P ⟶ Q) P.toOpen Q.toOpen where
  coe f x := f.hom.hom x
  coe_injective _ _ h := InducedWideCategory.Hom.ext (InducedCategory.Hom.ext
    (TopCat.ext (congrFun h)))

instance : ConcreteCategory (Polydisc 𝕜) (· ⟶ ·) where
  hom f := f
  ofHom f := f
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- A morphism `P ⟶ Q` of the native induced wide category is a continuous body map with
`MapClass.IsMap` point function; this extracts that membership. -/
lemma isMap_hom {P Q : Polydisc 𝕜} (f : P ⟶ Q) :
    MapClass.IsMap (f : P.toOpen → Q.toOpen) := f.property

/-- Realize a selected point map as a native regular body morphism, using the continuity
provided by `MapClass.continuous`. -/
def homMk {P Q : Polydisc 𝕜} (f : P.toOpen → Q.toOpen) (hf : MapClass.IsMap f) :
    P ⟶ Q := ⟨InducedCategory.homMk (TopCat.ofHom ⟨f, MapClass.continuous hf⟩), hf⟩

/-- Regular polydisc maps are equal if they agree on every point. -/
@[ext]
lemma hom_ext {P Q : Polydisc 𝕜} {f g : P ⟶ Q} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The underlying-space functor is the composite of the native wide-induced and induced
forgetful functors, sending `P` to its open body and a regular arrow to its continuous map. -/
def toTopCat : Polydisc 𝕜 ⥤ TopCat :=
  wideInducedFunctor (D := ContinuousBodyCategory 𝕜) (fun P : Polydisc 𝕜 ↦ P)
    (regularMapProperty (𝕜 := 𝕜)) ⋙
      inducedFunctor (fun P : Polydisc 𝕜 ↦ TopCat.of P.toOpen)

instance : (toTopCat (𝕜 := 𝕜)).Faithful :=
  inferInstanceAs ((wideInducedFunctor (D := ContinuousBodyCategory 𝕜) (fun P : Polydisc 𝕜 ↦ P)
    (regularMapProperty (𝕜 := 𝕜)) ⋙
      inducedFunctor (fun P : Polydisc 𝕜 ↦ TopCat.of P.toOpen)).Faithful)

/-- The regularity predicate includes every constant map between polydisc bodies. -/
class ConstantMapClass (𝕜 : Type u) [NontriviallyNormedField 𝕜] [MapClass 𝕜] : Prop where
  /-- A constant with value `y ∈ Q` is a regular map from `P` to `Q`. -/
  const_mem : ∀ (P Q : Polydisc 𝕜) (y : Q.toOpen), MapClass.IsMap (fun _ : P.toOpen ↦ y)

/-- Regularity of both coordinate projections and of pairing two regular maps into the
concatenated product polydisc. -/
class ProductMapClass (𝕜 : Type u) [NontriviallyNormedField 𝕜] [MapClass 𝕜] : Prop where
  /-- Left-coordinate projection is regular. -/
  fst_mem : ∀ P Q, MapClass.IsMap (productFstFun (P : Polydisc 𝕜) Q)
  /-- Right-coordinate projection is regular. -/
  snd_mem : ∀ P Q, MapClass.IsMap (productSndFun (P : Polydisc 𝕜) Q)
  /-- Pointwise concatenation of regular maps is regular. -/
  lift_mem : ∀ {R P Q : Polydisc 𝕜} {f : R.toOpen → P.toOpen}
    {g : R.toOpen → Q.toOpen}, MapClass.IsMap f → MapClass.IsMap g →
      MapClass.IsMap (productLiftFun f g)

section Products

variable [ProductMapClass 𝕜]

/-- The regular map from `P × Q` to `P` given by its left coordinate block. -/
def productFst (P Q : Polydisc 𝕜) : product P Q ⟶ P :=
  homMk (productFstFun P Q) (ProductMapClass.fst_mem P Q)

/-- The regular map from `P × Q` to `Q` given by its right coordinate block. -/
def productSnd (P Q : Polydisc 𝕜) : product P Q ⟶ Q :=
  homMk (productSndFun P Q) (ProductMapClass.snd_mem P Q)

/-- Pairing `f : R → P` and `g : R → Q` as the map `x ↦ [f x,g x]` into `P × Q`. -/
def productLift {R P Q : Polydisc 𝕜} (f : R ⟶ P) (g : R ⟶ Q) : R ⟶ product P Q :=
  homMk (productLiftFun f g) (ProductMapClass.lift_mem (isMap_hom f) (isMap_hom g))

/-- The first projection of a regular pairing is its first input map. -/
@[simp]
lemma productLift_fst {R P Q : Polydisc 𝕜} (f : R ⟶ P) (g : R ⟶ Q) :
    productLift f g ≫ productFst P Q = f :=
  hom_ext fun x ↦ productFstFun_lift f g x

/-- The second projection of a regular pairing is its second input map. -/
@[simp]
lemma productLift_snd {R P Q : Polydisc 𝕜} (f : R ⟶ P) (g : R ⟶ Q) :
    productLift f g ≫ productSnd P Q = g :=
  hom_ext fun x ↦ productSndFun_lift f g x

/-- Regular maps into a product polydisc agree if both coordinate projections agree. -/
lemma product_hom_ext {R P Q : Polydisc 𝕜} {f g : R ⟶ product P Q}
    (hfst : f ≫ productFst P Q = g ≫ productFst P Q)
    (hsnd : f ≫ productSnd P Q = g ≫ productSnd P Q) : f = g := by
  apply hom_ext
  intro x
  apply Subtype.ext
  have hleft := congrArg (fun h : R ⟶ P ↦ (h x).1) hfst
  have hright := congrArg (fun h : R ⟶ Q ↦ (h x).1) hsnd
  change productLeft P Q (f x) = productLeft P Q (g x) at hleft
  change productRight P Q (f x) = productRight P Q (g x) at hright
  exact (productMerge_left_right P Q (f x)).symm.trans
    ((congrArg (productMerge P Q) (Prod.ext hleft hright)).trans
      (productMerge_left_right P Q (g x)))

/-- The coordinate projections of the concatenated polydisc form a limiting binary fan,
assuming precisely the projection and pairing regularity laws. -/
def productIsBinaryProduct (P Q : Polydisc 𝕜) :
    IsLimit (BinaryFan.mk (productFst P Q) (productSnd P Q)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ productLift f g)
    (fun f g ↦ productLift_fst f g) (fun f g ↦ productLift_snd f g)
    (fun f g _m hm₁ hm₂ ↦ product_hom_ext (hm₁.trans (productLift_fst f g).symm)
      (hm₂.trans (productLift_snd f g).symm))

instance : HasBinaryProducts (Polydisc 𝕜) :=
  @hasBinaryProducts_of_hasLimit_pair _ _ ⟨⟨_, productIsBinaryProduct _ _⟩⟩

end Products

section Terminal

variable [ConstantMapClass 𝕜]

/-- The constant regular map from `P` to the center of the zero-dimensional polydisc. -/
def toZero (P : Polydisc 𝕜) : P ⟶ zero 𝕜 :=
  homMk (fun _ ↦ (zero 𝕜).centerPoint)
    (ConstantMapClass.const_mem P (zero 𝕜) (zero 𝕜).centerPoint)

/-- With constant-map regularity, the zero-dimensional polydisc is terminal. -/
def zeroIsTerminal : IsTerminal (zero 𝕜) :=
  IsTerminal.ofUniqueHom toZero fun _ _ ↦ hom_ext fun _ ↦ Subsingleton.elim _ _

instance : HasTerminal (Polydisc 𝕜) := (zeroIsTerminal (𝕜 := 𝕜)).hasTerminal

end Terminal

instance [ConstantMapClass 𝕜] [ProductMapClass 𝕜] : HasFiniteProducts (Polydisc 𝕜) :=
  hasFiniteProducts_of_has_binary_and_terminal

end SyntheticDifferentialGeometry.Polydisc
