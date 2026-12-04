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

A chosen predicate on continuous body maps specifies a category of regular polydiscs. The
predicate is a parameter of the object type, so different regularity theories on the same field
can coexist. Constants and coordinate products are separate optional interfaces: category
formation requires neither locality nor inverse regularity, and terminal and binary-product
constructions require only their respective closure laws.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace SyntheticDifferentialGeometry

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

namespace Polydisc

/-- A chosen regularity predicate on polydisc point maps containing identities and closed under
`(g,f) ↦ g ∘ f`, with every selected map continuous. -/
structure MapClass (𝕜 : Type u) [NontriviallyNormedField 𝕜] where
  /-- The selected point maps. -/
  IsMap : {P Q : Polydisc 𝕜} → (P.toOpen → Q.toOpen) → Prop
  /-- Each identity belongs to the predicate. -/
  id_mem : ∀ P, IsMap (fun x : (P : Polydisc 𝕜).toOpen ↦ x)
  /-- The composite of two selected maps is selected. -/
  comp_mem : ∀ {P Q R : Polydisc 𝕜} {f : P.toOpen → Q.toOpen}
    {g : Q.toOpen → R.toOpen}, IsMap f → IsMap g → IsMap (g ∘ f)
  /-- Every selected point map is continuous. -/
  continuous : ∀ {P Q : Polydisc 𝕜} {f : P.toOpen → Q.toOpen}, IsMap f → Continuous f

end Polydisc

/-- Polydisc objects labelled by a chosen regularity theory `D`. Their geometric bodies are the
polydiscs over `𝕜`; morphisms are the continuous body maps selected by `D.IsMap`. -/
def RegularPolydisc (_D : Polydisc.MapClass 𝕜) : Type u := Polydisc 𝕜

/-- A geometric polydisc as an object of the category labelled by `D`. -/
abbrev RegularPolydisc.ofPolydisc (D : Polydisc.MapClass 𝕜) (P : Polydisc 𝕜) :
    RegularPolydisc D := P

namespace Polydisc

/-- The category of polydisc objects whose morphisms are all continuous maps between their
open bodies, induced from the category of topological spaces. -/
abbrev ContinuousBodyCategory (𝕜 : Type u) [NontriviallyNormedField 𝕜] :=
  InducedCategory TopCat (fun P : Polydisc 𝕜 ↦ TopCat.of P.toOpen)

/-- The morphism property on continuous polydisc maps whose point functions satisfy `D.IsMap`. -/
def regularMapProperty (D : MapClass 𝕜) : MorphismProperty (ContinuousBodyCategory 𝕜) :=
  fun P Q f ↦ D.IsMap (P := P) (Q := Q) (fun x ↦ f.hom x)

instance (D : MapClass 𝕜) : (regularMapProperty D).IsMultiplicative where
  id_mem P := D.id_mem P
  comp_mem f g hf hg := D.comp_mem (f := fun x ↦ f.hom x) (g := fun x ↦ g.hom x) hf hg

instance (D : MapClass 𝕜) : Category (RegularPolydisc D) :=
  InducedWideCategory.category (D := ContinuousBodyCategory 𝕜)
    (fun P : RegularPolydisc D ↦ P) (regularMapProperty D)

variable {D : MapClass 𝕜}

instance {P Q : RegularPolydisc D} : FunLike (P ⟶ Q) P.toOpen Q.toOpen where
  coe f x := f.hom.hom x
  coe_injective _ _ h := InducedWideCategory.Hom.ext (InducedCategory.Hom.ext
    (TopCat.ext (congrFun h)))

instance : ConcreteCategory (RegularPolydisc D) (· ⟶ ·) where
  hom f := f
  ofHom f := f
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- The point function of a morphism in `RegularPolydisc D` satisfies `D.IsMap`. -/
lemma isMap_hom {P Q : RegularPolydisc D} (f : P ⟶ Q) :
    D.IsMap (f : P.toOpen → Q.toOpen) := f.property

/-- A point map satisfying `D.IsMap`, as a morphism of `RegularPolydisc D`, using the continuity
provided by the chosen regularity theory. -/
def homMk {P Q : RegularPolydisc D} (f : P.toOpen → Q.toOpen) (hf : D.IsMap f) :
    P ⟶ Q := ⟨InducedCategory.homMk (TopCat.ofHom ⟨f, D.continuous hf⟩), hf⟩

/-- Two morphisms of `RegularPolydisc D` are equal if they agree at every point. -/
@[ext]
lemma hom_ext {P Q : RegularPolydisc D} {f g : P ⟶ Q} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The underlying-space functor sends a regular polydisc to its open body and a morphism to
its continuous point map; it is the composite of the induced-wide and induced forgetful functors. -/
def toTopCat (D : MapClass 𝕜) : RegularPolydisc D ⥤ TopCat :=
  wideInducedFunctor (D := ContinuousBodyCategory 𝕜) (fun P : RegularPolydisc D ↦ P)
    (regularMapProperty D) ⋙ inducedFunctor (fun P : Polydisc 𝕜 ↦ TopCat.of P.toOpen)

instance : (toTopCat D).Faithful where
  map_injective {P Q} f g h := by
    apply hom_ext
    intro x
    exact congrArg (fun k : TopCat.of P.toOpen ⟶ TopCat.of Q.toOpen ↦ k x) h

/-- Every constant point map between polydisc bodies satisfies the chosen predicate `D.IsMap`. -/
class ConstantMapClass (D : MapClass 𝕜) : Prop where
  /-- A constant with value `y ∈ Q` is a regular map from `P` to `Q`. -/
  const_mem : ∀ (P Q : Polydisc 𝕜) (y : Q.toOpen), D.IsMap (fun _ : P.toOpen ↦ y)

/-- The chosen predicate `D.IsMap` contains both coordinate projections and the pairing of
regular maps into the concatenated product polydisc. -/
class ProductMapClass (D : MapClass 𝕜) : Prop where
  /-- Left-coordinate projection is regular. -/
  fst_mem : ∀ P Q, D.IsMap (productFstFun (P : Polydisc 𝕜) Q)
  /-- Right-coordinate projection is regular. -/
  snd_mem : ∀ P Q, D.IsMap (productSndFun (P : Polydisc 𝕜) Q)
  /-- Pointwise concatenation of regular maps is regular. -/
  lift_mem : ∀ {R P Q : Polydisc 𝕜} {f : R.toOpen → P.toOpen}
    {g : R.toOpen → Q.toOpen}, D.IsMap f → D.IsMap g → D.IsMap (productLiftFun f g)

section Products

variable [ProductMapClass D]

/-- The regular map from the concatenated product of `P` and `Q` to its left coordinate block. -/
def productFst (P Q : RegularPolydisc D) : (RegularPolydisc.ofPolydisc D (product P Q)) ⟶ P :=
  homMk (productFstFun P Q) (ProductMapClass.fst_mem P Q)

/-- The regular map from the concatenated product of `P` and `Q` to its right coordinate block. -/
def productSnd (P Q : RegularPolydisc D) : (RegularPolydisc.ofPolydisc D (product P Q)) ⟶ Q :=
  homMk (productSndFun P Q) (ProductMapClass.snd_mem P Q)

/-- The pairing of `f : R ⟶ P` and `g : R ⟶ Q` is the regular map `x ↦ [f x,g x]`. -/
def productLift {R P Q : RegularPolydisc D} (f : R ⟶ P) (g : R ⟶ Q) :
    R ⟶ (RegularPolydisc.ofPolydisc D (product P Q)) :=
  homMk (productLiftFun f g) (ProductMapClass.lift_mem (isMap_hom f) (isMap_hom g))

/-- The first projection of a regular pairing is its first input map. -/
@[simp]
lemma productLift_fst {R P Q : RegularPolydisc D} (f : R ⟶ P) (g : R ⟶ Q) :
    productLift f g ≫ productFst P Q = f :=
  hom_ext fun x ↦ productFstFun_lift f g x

/-- The second projection of a regular pairing is its second input map. -/
@[simp]
lemma productLift_snd {R P Q : RegularPolydisc D} (f : R ⟶ P) (g : R ⟶ Q) :
    productLift f g ≫ productSnd P Q = g :=
  hom_ext fun x ↦ productSndFun_lift f g x

/-- Regular maps into a product polydisc agree if both coordinate projections agree. -/
lemma product_hom_ext {R P Q : RegularPolydisc D}
    {f g : R ⟶ (RegularPolydisc.ofPolydisc D (product P Q))}
    (hfst : f ≫ productFst P Q = g ≫ productFst P Q)
    (hsnd : f ≫ productSnd P Q = g ≫ productSnd P Q) : f = g := by
  apply hom_ext
  intro x
  apply Subtype.ext
  have hleft := congrArg (fun h : R ⟶ P ↦ (h x).1) hfst
  have hright := congrArg (fun h : R ⟶ Q ↦ (h x).1) hsnd
  change productLeft P Q (f x).1 = productLeft P Q (g x).1 at hleft
  change productRight P Q (f x).1 = productRight P Q (g x).1 at hright
  exact (productMerge_left_right P Q (f x).1).symm.trans
    ((congrArg (productMerge P Q) (Prod.ext hleft hright)).trans
      (productMerge_left_right P Q (g x).1))

/-- With the projection and pairing regularity laws, the coordinate projections of the
concatenated product form a limiting binary fan in `RegularPolydisc D`. -/
def productIsBinaryProduct (P Q : RegularPolydisc D) :
    IsLimit (BinaryFan.mk (productFst P Q) (productSnd P Q)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ productLift f g)
    (fun f g ↦ productLift_fst f g) (fun f g ↦ productLift_snd f g)
    (fun f g _m hm₁ hm₂ ↦ product_hom_ext (hm₁.trans (productLift_fst f g).symm)
      (hm₂.trans (productLift_snd f g).symm))

instance : HasBinaryProducts (RegularPolydisc D) :=
  @hasBinaryProducts_of_hasLimit_pair _ _ ⟨⟨_, productIsBinaryProduct _ _⟩⟩

end Products

section Terminal

variable [ConstantMapClass D]

/-- The constant regular map to the center of the dimension-zero polydisc. -/
def toZero (P : RegularPolydisc D) : P ⟶ (RegularPolydisc.ofPolydisc D (zero 𝕜)) :=
  homMk (fun _ ↦ (zero 𝕜).centerPoint) (ConstantMapClass.const_mem P _ (zero 𝕜).centerPoint)

/-- With constant-map regularity, the zero-dimensional polydisc is terminal in
`RegularPolydisc D`. -/
def zeroIsTerminal : IsTerminal (RegularPolydisc.ofPolydisc D (zero 𝕜)) :=
  IsTerminal.ofUniqueHom toZero fun _ _ ↦ hom_ext fun _ ↦
    (show Subsingleton (zero 𝕜).toOpen from inferInstance).elim _ _

instance : HasTerminal (RegularPolydisc D) := (zeroIsTerminal (D := D)).hasTerminal

end Terminal

instance [ConstantMapClass D] [ProductMapClass D] : HasFiniteProducts (RegularPolydisc D) :=
  hasFiniteProducts_of_has_binary_and_terminal

end Polydisc
end SyntheticDifferentialGeometry
