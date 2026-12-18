/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.KernelObstructionExactFunctorMaps
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

/-!
# Whole-diagram exact-functor transport with actual coefficient actions

The published exact diagram object is extended to the original paired sequence
maps, using native short-complex functor transport. The actual coefficient ring
representation is mapped by the canonical additive-functor End ring map. This
earns an exact coefficient-diagram functor without supplying expected action or
comparison maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC uD vD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **An exact functor transports the actual original paired-diagram morphism.**
For exact additive `F:C→D` and original `b:S→T`, both short-complex maps are the
native `F.mapShortComplex` images, with their common original middle-object equality.

Source: the published exact diagram objects and native original short-complex map transport.
-/
def exactDiagramMap {S T : KernelObstructionDiagram C} (b : S ⟶ T) :
    exactDiagram F S ⟶ exactDiagram F T :=
  ⟨((F.mapShortComplex.map b.val.1), (F.mapShortComplex.map b.val.2)), by
    change F.map b.val.1.τ₃ = F.map b.val.2.τ₁
    exact F.congr_map b.property⟩

/-- **The exact original diagram transport is functorial on the actual two sequence maps.**
For exact additive `F:C→D`, \(S\mapsto F(S)\) uses the published exact objects and
the original native paired-map identities and composition.

Source: native short-complex functor identities and composition on both original sequences.
-/
def exactDiagramFunctor : KernelObstructionDiagram C ⥤ KernelObstructionDiagram D where
  obj S := exactDiagram F S
  map b := exactDiagramMap F b
  map_id S := by
    apply Subtype.ext
    apply Prod.ext
    · exact F.mapShortComplex.map_id S.first
    · exact F.mapShortComplex.map_id S.second
  map_comp b c := by
    apply Subtype.ext
    apply Prod.ext
    · exact F.mapShortComplex.map_comp b.val.1 c.val.1
    · exact F.mapShortComplex.map_comp b.val.2 c.val.2

/-- **Exact whole-diagram transport preserves sums of original paired maps.**
For original `b,c:S→T`, \(F(b+c)=F(b)+F(c)\), on all six original sequence components.

Source: original paired-map addition and the native additive functor map equations.
-/
instance : (exactDiagramFunctor F).Additive where
  map_add := by
    intro S T b c
    apply Subtype.ext
    apply Prod.ext <;> apply ShortComplex.Hom.ext
    all_goals exact F.map_add

variable {A : Type uA} [Ring A]

/-- **Exact whole-diagram transport carries the actual coefficient ring representation.**
For original coefficient diagram `S` over `A`, the representation is
\(A\xrightarrow{\rho_S}End(S)\xrightarrow{F_*}End(F(S))\), using the canonical
additive-functor End ring map on the original exact diagram functor.

Source: the original coefficient representation and canonical exact diagram End map.
-/
def exactCoefficientObject (S : CoefficientObstructionDiagram C A) :
    CoefficientObstructionDiagram D A where
  diagram := exactDiagram F S.diagram
  coefficient := ((exactDiagramFunctor F).mapEndRingHom S.diagram).comp S.coefficient

/-- **Exact whole-diagram transport retains the original coefficient intertwining square.**
For original `b:S→T` over `A`, the transported map has underlying native paired map
\(F(b.map)\), and its actual coefficient square is the image of `b.commute`.

Source: original coefficient intertwining and native functorial composition.
-/
def exactCoefficientMap {S T : CoefficientObstructionDiagram C A} (b : S ⟶ T) :
    exactCoefficientObject F S ⟶ exactCoefficientObject F T :=
  ⟨(exactDiagramFunctor F).map b.map, by
    intro a
    change (exactDiagramFunctor F).map (S.coefficient a).asHom ≫
        (exactDiagramFunctor F).map b.map =
      (exactDiagramFunctor F).map b.map ≫
        (exactDiagramFunctor F).map (T.coefficient a).asHom
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact (exactDiagramFunctor F).congr_map (b.commute a)⟩

/-- **Actual exact coefficient transport is a functor on original intertwining diagrams.**
For exact additive `F:C→D`, it retains the original paired maps and maps the actual
coefficient actions through the same canonical exact-diagram End ring map.

Source: actual exact coefficient objects/maps and native paired-diagram functor laws.
-/
def exactCoefficientFunctor :
    CoefficientObstructionDiagram C A ⥤ CoefficientObstructionDiagram D A where
  obj S := exactCoefficientObject F S
  map b := exactCoefficientMap F b
  map_id S := by apply Hom.ext; exact (exactDiagramFunctor F).map_id S.diagram
  map_comp b c := by apply Hom.ext; exact (exactDiagramFunctor F).map_comp b.map c.map

/-- **Exact coefficient transport preserves the original map addition.**
For original `b,c:S→T` over `A`, their transported coefficient map is additive
because the underlying original paired-diagram map is additive.

Source: the canonical additive exact diagram functor on original compatible maps.
-/
instance : (exactCoefficientFunctor (A := A) F).Additive where
  map_add := by
    intro S T b c
    apply Hom.ext
    exact (exactDiagramFunctor F).map_add

/-- **The transported coefficient action is the actual original End image.**
For exact `F`, original `S`, and `a:A`, the transported coefficient morphism is
\(F((\rho_S(a)).asHom)\) in the native mapped paired diagram.

Source: the canonical additive-functor End ring-map carrier equation.
-/
theorem exactCoefficientObject_action (S : CoefficientObstructionDiagram C A) (a : A) :
    ((exactCoefficientObject F S).coefficient a).asHom =
      (exactDiagramFunctor F).map (S.coefficient a).asHom := rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
