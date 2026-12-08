/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.ConstantCoend
public import MathlibExt.CategoryTheory.Limits.Shapes.CoendPreservation

/-!
# The original tensor-coend algorithm and its constructed forget comparison

The coefficient/weight tensor diagram and its coend define realization.
A terminal object of the indexing category gives the constant-coefficient
comparison, by evaluating the weight functor there. A natural tensor comparison
and ordinary colimit preservation give the realization comparison on every
coend generator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe uJ vJ uS vS uC vC uD vD
open CategoryTheory Opposite
namespace CategoryTheory.Limits.TensorCoend
variable {J : Type uJ} [Category.{vJ} J] {S : Type uS} [Category.{vS} S]
  {C : Type uC} [Category.{vC} C] (T : C ⥤ S ⥤ C) (K : J ⥤ S)

/-- The whole original coefficient/weight diagram before its coend. -/
@[reducible]
def diagram : (Jᵒᵖ ⥤ C) ⥤ (Jᵒᵖ ⥤ J ⥤ C) :=
  (Functor.whiskeringRight Jᵒᵖ C (J ⥤ C)).obj
    (T ⋙ (Functor.whiskeringLeft J S C).obj K)

/-- Constant coefficients retain the full original weight functor. -/
def constantDiagramIso (X : C) :
    (diagram T K).obj ((Functor.const Jᵒᵖ).obj X) ≅
      ConstantCoend.diagram (K ⋙ T.obj X) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j f
    apply NatTrans.ext
    funext k
    change (T.map (𝟙 X)).app (K.obj k) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [T.map_id, NatTrans.id_app, Category.id_comp])

section Coends
variable [∀ F : Jᵒᵖ ⥤ J ⥤ C, HasCoend F]

/-- The actual original realization algorithm is tensor diagram followed by coend. -/
@[reducible]
def functor : (Jᵒᵖ ⥤ C) ⥤ C := diagram T K ⋙ coendFunctor J C

/-- Every original coefficient arrow keeps its exact tensor/coend generator equation. -/
theorem map_ι {X Y : Jᵒᵖ ⥤ C} (f : X ⟶ Y) (j : J) :
    coend.ι ((diagram T K).obj X) j ≫ (functor T K).map f =
      (T.map (f.app (op j))).app (K.obj j) ≫ coend.ι ((diagram T K).obj Y) j :=
  coend.ι_map ((diagram T K).map f) j

/-- For `t` terminal in `J`, the coend with constant coefficient `X` is isomorphic to
`(T.obj X).obj (K.obj t)`. No terminality of `K.obj t` is required. -/
def constantIso (X : C) (t : J) (ht : IsTerminal t) :
    (functor T K).obj ((Functor.const Jᵒᵖ).obj X) ≅ (T.obj X).obj (K.obj t) :=
  (coendFunctor J C).mapIso (constantDiagramIso T K X) ≪≫
    ConstantCoend.iso (K ⋙ T.obj X) t ht

/-- On the generator at `j`, the constant comparison applies the weight functor to
`ht.from j : j ⟶ t` and then tensors with `X`. -/
theorem constantIso_ι (X : C) (t : J) (ht : IsTerminal t) (j : J) :
    coend.ι ((diagram T K).obj ((Functor.const Jᵒᵖ).obj X)) j ≫
        (constantIso T K X t ht).hom = (T.obj X).map (K.map (ht.from j)) := by
  erw [constantIso, Iso.trans_hom, ← Category.assoc, coend.ι_map, Category.assoc,
    ConstantCoend.iso_hom_ι]
  change 𝟙 _ ≫ (T.obj X).map (K.map (ht.from j)) = _
  exact Category.id_comp _

end Coends

section Transport
variable {D : Type uD} [Category.{vD} D]
  (G : C ⥤ D) (T' : D ⥤ S ⥤ D)
  (e : T ⋙ (Functor.whiskeringRight S C D).obj G ≅ G ⋙ T')

/-- The full natural scalar comparison identifies the two original weighted tensor diagrams. -/
def diagramIso (X : Jᵒᵖ ⥤ C) :
    coendMapBifunctor G ((diagram T K).obj X) ≅ (diagram T' K).obj (X ⋙ G) :=
  NatIso.ofComponents (fun j =>
    NatIso.ofComponents (fun k => (e.app (X.obj j)).app (K.obj k)) (by
      intro k l f
      exact (e.hom.app (X.obj j)).naturality (K.map f))) (by
    intro i j f
    apply NatTrans.ext
    funext k
    exact congrArg (fun h => h.app (K.obj k)) (e.hom.naturality (X.map f)))

variable [∀ F : Jᵒᵖ ⥤ J ⥤ C, HasCoend F]
  [∀ F : Jᵒᵖ ⥤ J ⥤ D, HasCoend F]
  [∀ F : Jᵒᵖ ⥤ J ⥤ C, PreservesColimit (multispanIndexCoend F).multispan G]

/-- Ordinary coend preservation and the actual tensor comparison construct both
forget directions. -/
def forgetIso (X : Jᵒᵖ ⥤ C) :
    G.obj ((functor T K).obj X) ≅ (functor T' K).obj (X ⋙ G) :=
  coendMapIso G ((diagram T K).obj X) ≪≫
    (coendFunctor J D).mapIso (diagramIso T K G T' e X)

/-- The forget comparison keeps the actual tensor comparison on every original coend generator. -/
theorem forgetIso_ι (X : Jᵒᵖ ⥤ C) (j : J) :
    G.map (coend.ι ((diagram T K).obj X) j) ≫ (forgetIso T K G T' e X).hom =
      (e.hom.app (X.obj (op j))).app (K.obj j) ≫
        coend.ι ((diagram T' K).obj (X ⋙ G)) j := by
  erw [forgetIso, Iso.trans_hom, ← Category.assoc, coendMapIso_hom_ι, coend.ι_map]
  rfl

/-- Every complete original coefficient arrow preserves the constructed forget comparison. -/
theorem forgetIso_naturality {X Y : Jᵒᵖ ⥤ C} (f : X ⟶ Y) :
    G.map ((functor T K).map f) ≫ (forgetIso T K G T' e Y).hom =
      (forgetIso T K G T' e X).hom ≫ (functor T' K).map (Functor.whiskerRight f G) := by
  apply coendMap_hom_ext G ((diagram T K).obj X)
  intro j
  erw [← Category.assoc, ← G.map_comp, map_ι, G.map_comp, Category.assoc,
    forgetIso_ι]
  conv_rhs => erw [← Category.assoc, forgetIso_ι, Category.assoc, map_ι]
  have h := congrArg (fun z => z.app (K.obj j)) (e.hom.naturality (f.app (op j)))
  change G.map ((T.map (f.app (op j))).app (K.obj j)) ≫
      (e.hom.app (Y.obj (op j))).app (K.obj j) =
    (e.hom.app (X.obj (op j))).app (K.obj j) ≫
      (T'.map (G.map (f.app (op j)))).app (K.obj j) at h
  change G.map ((T.map (f.app (op j))).app (K.obj j)) ≫
      (e.hom.app (Y.obj (op j))).app (K.obj j) ≫
        coend.ι ((diagram T' K).obj (Y ⋙ G)) j =
    (e.hom.app (X.obj (op j))).app (K.obj j) ≫
      (T'.map (G.map (f.app (op j)))).app (K.obj j) ≫
        coend.ι ((diagram T' K).obj (Y ⋙ G)) j
  simpa only [Category.assoc] using congrArg
    (fun z => z ≫ coend.ι ((diagram T' K).obj (Y ⋙ G)) j) h

end Transport
end CategoryTheory.Limits.TensorCoend
