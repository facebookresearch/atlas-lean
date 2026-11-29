/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Transport of coaugmentation reduction

A strong monoidal functor transports the standard unit comonoid and an actual
coaugmentation. An additive functor maps the split counit-kernel decomposition.
The reduced comparison is therefore an isomorphism without assuming kernel
preservation: its inverse is target inclusion followed by the image projection.
It preserves the reduced coproduct and is natural on coaugmented comonoid maps.
Source and target object and morphism universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v u' v' u'' v''

namespace CategoryTheory.ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

namespace Noncounital

variable (F : C ⥤ D) [F.OplaxMonoidal]

/-- The image reduced coproduct uses the native inverse tensor comparison.
Its coassociativity is transported from the actual input coproduct. -/
def transportObj (B : Noncounital C) : Noncounital D :=
  ⟨{ V := F.obj (carrier B)
     str := F.map (comul B) ≫ Functor.OplaxMonoidal.δ F _ _ }, by
    change (F.map (comul B) ≫ Functor.OplaxMonoidal.δ F _ _) ≫
      F.obj (carrier B) ◁ (F.map (comul B) ≫ Functor.OplaxMonoidal.δ F _ _) = _
    simp_rw [comp_whiskerRight, Category.assoc,
      Functor.OplaxMonoidal.δ_natural_left_assoc, whiskerLeft_comp,
      Functor.OplaxMonoidal.δ_natural_right_assoc, ← F.map_comp_assoc,
      coassoc B, F.map_comp, Category.assoc, Functor.OplaxMonoidal.associativity]⟩

/-- Native inverse tensor naturality transports actual noncounital morphisms. -/
def transportMap {B B' : Noncounital C} (f : B ⟶ B') :
    transportObj F B ⟶ transportObj F B' :=
  ObjectProperty.homMk
    { f := F.map (map f)
      h := by
        change F.map (comul B) ≫ Functor.OplaxMonoidal.δ F _ _ ≫
          (F.map (map f) ⊗ₘ F.map (map f)) =
            F.map (map f) ≫ F.map (comul B') ≫ Functor.OplaxMonoidal.δ F _ _
        rw [Functor.OplaxMonoidal.δ_natural_assoc, ← F.map_comp_assoc,
          map_comul, F.map_comp] }

/-- Noncounital transport reuses the native coalgebra and full-subcategory categories. -/
def transport : Noncounital C ⥤ Noncounital D where
  obj := transportObj F
  map := transportMap F
  map_id B := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    exact F.map_id (carrier B)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    exact F.map_comp (map f) (map g)

/-- Native identity transport preserves a noncounital comonoid, with the
identity carrier map and the actual identity inverse tensor comparison. -/
def transportIdIso : transport (𝟭 C) ≅ 𝟭 (Noncounital C) :=
  NatIso.ofComponents (fun B =>
    (coassociativeObjects C).isoMk (Endofunctor.Coalgebra.isoMk
      (Iso.refl (carrier B)) (by
        change (comul B ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _ ≫ comul B
        simp only [id_tensorHom_id, Category.comp_id, Category.id_comp]))) (by
      intro B B' f
      apply ObjectProperty.hom_ext
      apply Endofunctor.Coalgebra.ext
      change map f ≫ 𝟙 _ = 𝟙 _ ≫ map f
      rw [Category.comp_id, Category.id_comp])

variable {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  (G : D ⥤ E) [G.OplaxMonoidal]

/-- Noncounital transport through a composite agrees naturally with iterated
transport. The identity carrier map is compatible by actual inverse tensor composition. -/
def transportCompIso : transport (F ⋙ G) ≅ transport F ⋙ transport G :=
  NatIso.ofComponents (fun B =>
    (coassociativeObjects E).isoMk (Endofunctor.Coalgebra.isoMk
      (Iso.refl (G.obj (F.obj (carrier B)))) (by
        change (G.map (F.map (comul B)) ≫
            (G.map (Functor.OplaxMonoidal.δ F _ _) ≫
              Functor.OplaxMonoidal.δ G _ _)) ≫ (𝟙 _ ⊗ₘ 𝟙 _) =
          𝟙 _ ≫ (G.map (F.map (comul B) ≫ Functor.OplaxMonoidal.δ F _ _) ≫
            Functor.OplaxMonoidal.δ G _ _)
        simp only [G.map_comp, id_tensorHom_id, Category.comp_id,
          Category.id_comp, Category.assoc]))) (by
      intro B B' f
      apply ObjectProperty.hom_ext
      apply Endofunctor.Coalgebra.ext
      change G.map (F.map (map f)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map (map f))
      rw [Category.comp_id, Category.id_comp])

end Noncounital

namespace Reduction

attribute [local instance] ComonObj.instTensorUnit

variable (F : C ⥤ D) [F.Monoidal]

/-- The strong monoidal unit comparison is an actual isomorphism of the native
standard unit comonoid with its image comonoid. -/
def unitComonIso : Comon.trivial D ≅ (F.mapComon).obj (Comon.trivial C) :=
  Comon.mkIso (Functor.Monoidal.εIso F) (by
    change Functor.LaxMonoidal.ε F ≫
      (F.map (𝟙 (𝟙_ C)) ≫ Functor.OplaxMonoidal.η F) = 𝟙 (𝟙_ D)
    rw [F.map_id, Category.id_comp, Functor.Monoidal.ε_η]) (by
    change Functor.LaxMonoidal.ε F ≫ F.map (λ_ (𝟙_ C)).inv ≫
      Functor.OplaxMonoidal.δ F (𝟙_ C) (𝟙_ C) =
        (λ_ (𝟙_ D)).inv ≫
          (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F)
    rw [Functor.Monoidal.map_leftUnitor_inv]
    simp only [Category.assoc]
    rw [Functor.Monoidal.μ_δ, Category.comp_id,
      leftUnitor_inv_naturality_assoc, ← tensorHom_def'])

/-- A strong monoidal functor acts on actual coaugmented comonoids by native
comonoid transport and native change of the under-category base object. -/
def transport : Coaugmented C ⥤ Coaugmented D :=
  Under.post (X := Comon.trivial C) F.mapComon ⋙ Under.map (unitComonIso F).hom

/-- The transported point is exactly the already public primitive point formula. -/
theorem transport_point (A : Coaugmented C) :
    ((transport F).obj A).hom.hom = primitivePoint F A.hom.hom := rfl

/-- Coaugmentation transport through the identity is naturally the original
pointed comonoid. The unit, counit and coproduct identity comparisons are explicit. -/
def transportIdIso : transport (𝟭 C) ≅ 𝟭 (Coaugmented C) :=
  NatIso.ofComponents (fun A =>
    Under.isoMk (Comon.mkIso (Iso.refl A.right.X) (by
      change 𝟙 _ ≫ ε[A.right.X] = ε[A.right.X] ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]) (by
      change 𝟙 _ ≫ Δ[A.right.X] = (Δ[A.right.X] ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      simp only [id_tensorHom_id, Category.comp_id, Category.id_comp])) (by
        apply Comon.ext
        change (𝟙 _ ≫ A.hom.hom) ≫ 𝟙 _ = A.hom.hom
        rw [Category.id_comp, Category.comp_id])) (by
      intro A B f
      apply Under.UnderMorphism.ext
      apply Comon.ext
      change f.right.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.right.hom
      rw [Category.comp_id, Category.id_comp])

section Composition

variable {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  (G : D ⥤ E) [G.Monoidal]

/-- Coaugmentation transport through a composite agrees naturally with
iterated transport. The identity carrier isomorphism uses the actual composite
unit, counit and inverse tensor formulas, including their association of maps. -/
def transportCompIso : transport (F ⋙ G) ≅ transport F ⋙ transport G :=
  NatIso.ofComponents (fun A =>
    Under.isoMk (Comon.mkIso (Iso.refl (G.obj (F.obj A.right.X))) (by
      change 𝟙 _ ≫ (G.map (F.map ε[A.right.X] ≫ Functor.OplaxMonoidal.η F) ≫
          Functor.OplaxMonoidal.η G) =
        G.map (F.map ε[A.right.X]) ≫
          (G.map (Functor.OplaxMonoidal.η F) ≫ Functor.OplaxMonoidal.η G)
      simp only [G.map_comp, Category.assoc, Category.id_comp]) (by
      change 𝟙 _ ≫ (G.map (F.map Δ[A.right.X] ≫
          Functor.OplaxMonoidal.δ F _ _) ≫ Functor.OplaxMonoidal.δ G _ _) =
        (G.map (F.map Δ[A.right.X]) ≫
          (G.map (Functor.OplaxMonoidal.δ F _ _) ≫
            Functor.OplaxMonoidal.δ G _ _)) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      simp only [G.map_comp, id_tensorHom_id, Category.comp_id,
        Category.id_comp, Category.assoc])) (by
        apply Comon.ext
        change ((Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F)) ≫
            G.map (F.map A.hom.hom)) ≫ 𝟙 _ =
          Functor.LaxMonoidal.ε G ≫
            G.map (Functor.LaxMonoidal.ε F ≫ F.map A.hom.hom)
        simp only [G.map_comp, Category.comp_id, Category.assoc])) (by
      intro A B f
      apply Under.UnderMorphism.ext
      apply Comon.ext
      change G.map (F.map f.right.hom) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map f.right.hom)
      rw [Category.comp_id, Category.id_comp])

end Composition

variable [Preadditive C] [Preadditive D] [MonoidalPreadditive C]
  [MonoidalPreadditive D] [HasKernels C] [HasKernels D] [F.Additive]

attribute [local instance] Functor.obj.instComonObj

variable (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X)

/-- The public transported primitive point is a genuine coaugmentation because
the strong monoidal unit comparison and image point are comonoid morphisms. -/
instance primitivePoint_isComonHom [IsComonHom η] :
    IsComonHom (primitivePoint F η) := by
  change IsComonHom ((unitComonIso F).hom.hom ≫ F.map η)
  infer_instance

variable [IsComonHom η]

/-- The native image of the reduced inclusion descends to the target counit kernel. -/
def comparison : F.obj (reduced X) ⟶ reduced (F.obj X) :=
  kernel.lift ε[F.obj X] (F.map (inclusion X)) (by
    change F.map (inclusion X) ≫
      (F.map ε[X] ≫ Functor.OplaxMonoidal.η F) = 0
    rw [← Category.assoc, ← F.map_comp, inclusion_counit, F.map_zero, zero_comp])

/-- The comparison retains the actual image inclusion. -/
@[reassoc (attr := simp)]
theorem comparison_inclusion :
    comparison F X ≫ inclusion (F.obj X) = F.map (inclusion X) := kernel.lift_ι _ _ _

/-- The mapped complement projection equals the actual target projection after
comparison. Additivity transports id−εη and the strong unit equations cancel. -/
@[reassoc]
theorem projection_comparison :
    F.map (projection X η) ≫ comparison F X =
      projection (F.obj X) (primitivePoint F η) := by
  apply (cancel_mono (inclusion (F.obj X))).mp
  rw [Category.assoc, comparison_inclusion, ← F.map_comp, projection_inclusion,
    F.map_sub, F.map_id, F.map_comp, projection_inclusion]
  change 𝟙 (F.obj X) - F.map ε[X] ≫ F.map η =
    𝟙 (F.obj X) -
      (F.map ε[X] ≫ Functor.OplaxMonoidal.η F) ≫
        (Functor.LaxMonoidal.ε F ≫ F.map η)
  rw [Category.assoc, ← Category.assoc (Functor.OplaxMonoidal.η F),
    Functor.Monoidal.η_ε, Category.id_comp]

/-- The actual split maps supply the inverse of the reduced comparison.
No preservation hypothesis is imposed on the counit kernel. -/
def comparisonIso : F.obj (reduced X) ≅ reduced (F.obj X) where
  hom := comparison F X
  inv := inclusion (F.obj X) ≫ F.map (projection X η)
  hom_inv_id := by
    rw [← Category.assoc, comparison_inclusion, ← F.map_comp,
      inclusion_projection, F.map_id]
  inv_hom_id := by
    rw [Category.assoc, projection_comparison, inclusion_projection]

/-- The reduced comparison commutes with the derived reduced coproducts.
Precomposing by the image split projection reduces it to inverse tensor naturality. -/
@[reassoc]
theorem comparison_comul :
    comparison F X ≫ comul (F.obj X) (primitivePoint F η) =
      F.map (comul X η) ≫ Functor.OplaxMonoidal.δ F (reduced X) (reduced X) ≫
        (comparison F X ⊗ₘ comparison F X) := by
  have hep : Epi (F.map (projection X η)) := by
    refine ⟨fun {Y} f g h => ?_⟩
    have hi := congrArg (fun t => F.map (inclusion X) ≫ t) h
    simpa only [← Category.assoc, ← F.map_comp, inclusion_projection,
      F.map_id, Category.id_comp] using hi
  letI := hep
  apply (cancel_epi (F.map (projection X η))).mp
  rw [projection_comparison_assoc, projection_comul, ← F.map_comp_assoc,
    projection_comul, F.map_comp, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural_assoc, Category.assoc,
    tensorHom_comp_tensorHom]
  simp only [projection_comparison]
  rfl

/-- Reduction comparison is a morphism of the actual native noncounital coalgebras. -/
def comparisonNoncounital :
    (Noncounital.transport F).obj (toNoncounital X η) ⟶
      toNoncounital (F.obj X) (primitivePoint F η) :=
  ObjectProperty.homMk
    { f := comparison F X
      h := (comparison_comul F X η).symm }

/-- The reduced carrier isomorphism is an isomorphism of noncounital comonoids. -/
def comparisonNoncounitalIso :
    (Noncounital.transport F).obj (toNoncounital X η) ≅
      toNoncounital (F.obj X) (primitivePoint F η) :=
  (coassociativeObjects D).isoMk
    (Endofunctor.Coalgebra.isoMk (comparisonIso F X η) (comparison_comul F X η).symm)

variable {X η} {Y : C} [ComonObj Y] (η' : 𝟙_ C ⟶ Y) [IsComonHom η']

/-- The canonical reduced comparison is natural for actual comonoid maps.
The comparison map depends only on counits; point preservation is not needed here. -/
@[reassoc]
theorem comparison_naturality (f : X ⟶ Y) [IsComonHom f] :
    F.map (map f) ≫ comparison F Y = comparison F X ≫ map (F.map f) := by
  apply (cancel_mono (inclusion (F.obj Y))).mp
  rw [Category.assoc, comparison_inclusion, ← F.map_comp, map_inclusion,
    F.map_comp, Category.assoc, map_inclusion, ← Category.assoc, comparison_inclusion]

/-- The actual reduced noncounital comparisons form a natural isomorphism
between transport after reduction and reduction after coaugmented transport. -/
def transportIso :
    functor ⋙ Noncounital.transport F ≅ transport F ⋙ functor :=
  NatIso.ofComponents
    (fun A => comparisonNoncounitalIso F A.right.X A.hom.hom) (by
      intro A B f
      apply ObjectProperty.hom_ext
      apply Endofunctor.Coalgebra.ext
      exact comparison_naturality F f.right.hom)

/-- Identity comparison agrees with the actual identity transport isomorphisms.
The point and coproduct dictionaries are compared by native comonoid isomorphisms. -/
theorem comparison_identity (A : Coaugmented C) :
    comparisonNoncounital (𝟭 C) A.right.X A.hom.hom ≫
        functor.map ((transportIdIso (C := C)).hom.app A) =
      (Noncounital.transportIdIso (C := C)).hom.app (functor.obj A) := by
  apply ObjectProperty.hom_ext
  apply Endofunctor.Coalgebra.ext
  apply (cancel_mono (inclusion A.right.X)).mp
  change comparison (𝟭 C) A.right.X ≫
      map (((transportIdIso (C := C)).hom.app A).right.hom) ≫ inclusion A.right.X =
    𝟙 (reduced A.right.X) ≫ inclusion A.right.X
  rw [Category.assoc, map_inclusion, ← Category.assoc, comparison_inclusion]
  change inclusion A.right.X ≫ 𝟙 _ = 𝟙 _ ≫ inclusion A.right.X
  rw [Category.comp_id, Category.id_comp]

section ComparisonComposition

variable {E : Type u''} [Category.{v''} E] [Preadditive E]
  [MonoidalCategory E] [MonoidalPreadditive E] [HasKernels E]
  (G : D ⥤ E) [G.Additive] [G.Monoidal]

/-- Reduction comparison through a composite is the iterated comparison after
the actual noncounital and coaugmentation composition isomorphisms. The carrier
identity maps are explicit; no comparison compatibility is supplied as input. -/
theorem comparison_composition (A : Coaugmented C) :
    comparisonNoncounital (F ⋙ G) A.right.X A.hom.hom ≫
        functor.map ((transportCompIso F G).hom.app A) =
      (Noncounital.transportCompIso F G).hom.app (functor.obj A) ≫
        (Noncounital.transport G).map (comparisonNoncounital F A.right.X A.hom.hom) ≫
          comparisonNoncounital G ((transport F).obj A).right.X
            ((transport F).obj A).hom.hom := by
  apply ObjectProperty.hom_ext
  apply Endofunctor.Coalgebra.ext
  apply (cancel_mono (inclusion ((transport G).obj ((transport F).obj A)).right.X)).mp
  change comparison (F ⋙ G) A.right.X ≫
      map (((transportCompIso F G).hom.app A).right.hom) ≫
        inclusion ((transport G).obj ((transport F).obj A)).right.X =
    𝟙 (G.obj (F.obj (reduced A.right.X))) ≫ G.map (comparison F A.right.X) ≫
      comparison G ((transport F).obj A).right.X ≫
        inclusion ((transport G).obj ((transport F).obj A)).right.X
  simp only [Category.id_comp, Category.assoc, map_inclusion, comparison_inclusion]
  change G.map (F.map (inclusion A.right.X)) ≫ 𝟙 _ =
    G.map (comparison F A.right.X) ≫ G.map (inclusion ((transport F).obj A).right.X)
  rw [← G.map_comp, comparison_inclusion, Category.comp_id]

end ComparisonComposition

end Reduction

end CategoryTheory.ComonObj
