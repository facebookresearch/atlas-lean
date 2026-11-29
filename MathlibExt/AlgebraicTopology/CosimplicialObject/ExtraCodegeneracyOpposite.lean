/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.NormalizedInjectiveResolution

/-!
# Extra codegeneracies transported from actual simplicial diagrams

Native right-op converts an augmented simplicial object P into a coaugmented cosimplicial
object. Applying F.op to this object presents the same original F(P) diagram in its double
opposite. The canonical comparison has identity point and simplex components.

A native extra degeneracy of F(P) therefore provides the actual extra codegeneracy needed
by the normalized injective factory. Its section and all extra operators are the original
maps taken twice to the opposite. Their native identities are transported by map and ofIso,
without a separate contraction structure or an assumed comparison square.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe uC vC uD vD

namespace AlgebraicTopology.NormalizedCoaugmentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (P : SimplicialObject.Augmented C)

/-- The same F(P) diagram has a canonical identity-component presentation after right-op
and transport by F.op. The given simplex and augmentation maps remain unchanged. -/
def rightOpMappedIso :
    NormalizedAugmentation.mapped (opOp D) (NormalizedAugmentation.mapped F P) ≅
      NormalizedAugmentation.mapped F.op.op (oppositeAugmented P.rightOp) := by
  refine Comma.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => ?_))
    (Iso.refl _) ?_
  · simp only [Category.id_comp, Category.comp_id]
    rfl
  · ext Δ
    simp only [Functor.map_id, Category.id_comp, Category.comp_id]
    rfl

/-- The point component is the identity on the actual double-opposite coefficient point. -/
@[simp]
theorem rightOpMappedIso_hom_right : (rightOpMappedIso F P).hom.right = 𝟙 _ := rfl

/-- Every forward simplex component is the identity on its actual double-opposite object. -/
@[simp]
theorem rightOpMappedIso_hom_left_app (n : SimplexCategoryᵒᵖ) :
    (rightOpMappedIso F P).hom.left.app n = 𝟙 _ := rfl

/-- Every inverse point component is the identity. -/
@[simp]
theorem rightOpMappedIso_inv_right : (rightOpMappedIso F P).inv.right = 𝟙 _ := rfl

/-- Every inverse simplex component is the identity. -/
@[simp]
theorem rightOpMappedIso_inv_left_app (n : SimplexCategoryᵒᵖ) :
    (rightOpMappedIso F P).inv.left.app n = 𝟙 _ := rfl

/-- Native map and ofIso transport the given after-F extra degeneracy into the opposite
cosimplicial codegeneracy representation required by the raw injective factory. -/
def rightOpExtraCodegeneracy
    (ed : SimplicialObject.Augmented.ExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    MappedExtraCodegeneracy F.op P.rightOp :=
  SimplicialObject.Augmented.ExtraDegeneracy.ofIso (rightOpMappedIso F P)
    (ed.map (opOp D))

/-- The extra codegeneracy section is the original section taken twice to the opposite. -/
@[simp]
theorem rightOpExtraCodegeneracy_s'
    (ed : SimplicialObject.Augmented.ExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    (rightOpExtraCodegeneracy F P ed).s' = ed.s'.op.op := by
  change (rightOpMappedIso F P).inv.right ≫ ed.s'.op.op ≫
    (rightOpMappedIso F P).hom.left.app (op (SimplexCategory.mk 0)) = _
  rw [rightOpMappedIso_inv_right, rightOpMappedIso_hom_left_app,
    Category.id_comp, Category.comp_id]

/-- Every extra operator is the original operator taken twice to the opposite. -/
@[simp]
theorem rightOpExtraCodegeneracy_s
    (ed : SimplicialObject.Augmented.ExtraDegeneracy (NormalizedAugmentation.mapped F P))
    (n : ℕ) : (rightOpExtraCodegeneracy F P ed).s n = (ed.s n).op.op := by
  change (rightOpMappedIso F P).inv.left.app (op (SimplexCategory.mk n)) ≫
    (ed.s n).op.op ≫
      (rightOpMappedIso F P).hom.left.app (op (SimplexCategory.mk (n + 1))) = _
  rw [rightOpMappedIso_inv_left_app, rightOpMappedIso_hom_left_app,
    Category.id_comp, Category.comp_id]

end AlgebraicTopology.NormalizedCoaugmentation

end
