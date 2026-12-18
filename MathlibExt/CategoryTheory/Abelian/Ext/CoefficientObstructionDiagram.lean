/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionCoefficientModules
public import Mathlib.Algebra.Group.TransferInstance

/-!
# Actual ring-coefficient obstruction diagrams

An object is an original paired short exact diagram and an actual ring
representation in its endomorphisms. A morphism is the original compatible
sequence map satisfying the actual coefficient square. The category identity
and composition laws retain those native maps; no desired module-valued
quotient or comparison isomorphism is supplied as data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe u v uA

variable (C : Type u) [Category.{v} C] [Abelian C] (A : Type uA) [Ring A]

/-- **A coefficient obstruction diagram has its original actual ring representation.**
For a ring `A`, the data are a native `KernelObstructionDiagram C` and
\(\rho:A\to\operatorname{End}(S)\). Neither a module nor an obstruction outcome is assumed.

Source: the original diagram and actual coefficient ring map.
-/
structure CoefficientObstructionDiagram where
  diagram : KernelObstructionDiagram C
  coefficient : A →+* End diagram

namespace CoefficientObstructionDiagram

variable {C A}

/-- **An original coefficient diagram map satisfies the actual End intertwining square.**
For coefficient diagrams `S,T`, its native map `f:S.diagram→T.diagram` satisfies
\(f\rho_S(a)=\rho_T(a)f\) for every original `a ∈ A`.

Source: the original compatible sequence map and coefficient equation.
-/
@[ext]
structure Hom (S T : CoefficientObstructionDiagram C A) where
  map : S.diagram ⟶ T.diagram
  commute : ∀ a : A, (S.coefficient a).asHom ≫ map = map ≫ (T.coefficient a).asHom

/-- **The coefficient diagram identity retains its actual native identity map.**
Source: the original identity coefficient square.
-/
def homId (S : CoefficientObstructionDiagram C A) : Hom S S :=
  ⟨𝟙 _, by intro a; simp⟩

/-- **Original coefficient diagram maps compose with their actual intertwining equations.**
For `f:S→T`, `g:T→U`, the composite equation is
\((gf)\rho_S(a)=\rho_U(a)(gf)\), using the original two squares.

Source: native category associativity and the actual coefficient maps.
-/
def homComp {S T U : CoefficientObstructionDiagram C A} (f : Hom S T) (g : Hom T U) :
    Hom S U :=
  ⟨f.map ≫ g.map, by
    intro a
    rw [← Category.assoc, f.commute a, Category.assoc, g.commute a, Category.assoc]⟩

/-- **Actual coefficient diagrams and their original intertwining maps form a category.**
All category laws are those of the native compatible sequence maps.

Source: the original map identity and composition.
-/
instance : Category.{v} (CoefficientObstructionDiagram C A) where
  Hom := Hom
  id := homId
  comp := homComp
  id_comp := by
    intro S T f
    apply Hom.ext
    simp [homId, homComp]
  comp_id := by
    intro S T f
    apply Hom.ext
    simp [homId, homComp]
  assoc := by
    intro S T U V f g h
    apply Hom.ext
    simp [homComp, Category.assoc]

/-- **Original coefficient-compatible maps form an additive subgroup of diagram maps.**
For actual `S,T` over `A`, the subgroup consists exactly of maps satisfying
\(f\rho_S(a)=\rho_T(a)f\) for every `a:A`. Closure uses native bilinearity.

Source: the actual coefficient equations and preadditivity of original diagram maps.
-/
def compatibleMaps (S T : CoefficientObstructionDiagram C A) :
    AddSubgroup (S.diagram ⟶ T.diagram) where
  carrier f := ∀ a : A, (S.coefficient a).asHom ≫ f = f ≫ (T.coefficient a).asHom
  zero_mem' := by intro a; simp
  add_mem' := by
    intro f g hf hg a
    simp only [Preadditive.comp_add, Preadditive.add_comp, hf a, hg a]
  neg_mem' := by
    intro f hf a
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, hf a]

/-- **An actual coefficient morphism is precisely its compatible original map.**
For actual `S,T`, \(\operatorname{Hom}(S,T)\simeq compatibleMaps(S,T)\),
with no change to the underlying diagram morphism.

Source: the original map and the same coefficient-square proof.
-/
def homEquivCompatible (S T : CoefficientObstructionDiagram C A) :
    (S ⟶ T) ≃ compatibleMaps S T where
  toFun f := ⟨f.map, f.commute⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv f := by cases f; rfl
  right_inv f := by cases f; rfl

/-- **Addition of coefficient morphisms retains the original sum of diagram maps.**
For actual `S,T`, the additive group is transferred from their proved compatible
subgroup. In particular, the underlying map of `f+g` is `f.map+g.map`.

Source: native additive-group transfer along the original-map equivalence.
-/
instance (S T : CoefficientObstructionDiagram C A) : AddCommGroup (S ⟶ T) :=
  (homEquivCompatible S T).addCommGroup

/-- **Actual coefficient diagrams are preadditive with their original map operations.**
For actual `S,T,U` over `A`, composition distributes over sums of compatible maps.
The coefficient square is retained by the proved additive-subgroup closure.

Source: native bilinearity of the original paired-diagram category.
-/
instance : Preadditive (CoefficientObstructionDiagram C A) where
  add_comp S T U f f' g := by
    apply Hom.ext
    change (f.map + f'.map) ≫ g.map = f.map ≫ g.map + f'.map ≫ g.map
    exact Preadditive.add_comp S.diagram T.diagram U.diagram f.map f'.map g.map
  comp_add S T U f g g' := by
    apply Hom.ext
    change f.map ≫ (g.map + g'.map) = f.map ≫ g.map + f.map ≫ g'.map
    exact Preadditive.comp_add S.diagram T.diagram U.diagram f.map g.map g'.map

end CoefficientObstructionDiagram

end CategoryTheory.Abelian.Ext
