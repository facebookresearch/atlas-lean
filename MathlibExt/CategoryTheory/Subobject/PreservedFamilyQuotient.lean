/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Subobject.PreservedIntersection
public import MathlibExt.CategoryTheory.Subobject.PreservedFamilySum
public import MathlibExt.CategoryTheory.Subobject.PreservedQuotient

/-!
# Quotients of mapped boundary and cycle families

The two family charts come from the actual preserved wide pullback and
coproduct/image factor diagrams. The quotient chart uses only preservation
of its actual inclusion cokernel and retains the mapped projection square.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v u' v' w t

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  [∀ A : C, CompleteSemilatticeInf (Subobject A)]
  [∀ A : C, CompleteSemilatticeSup (Subobject A)]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
  [∀ A : D, CompleteSemilatticeInf (Subobject A)]
  [∀ A : D, CompleteSemilatticeSup (Subobject A)]
variable (F : C ⥤ D) [F.Additive]
variable {ι : Type w} {κ : Type t} {X : C}
variable (Z : ι → Subobject X) (B : κ → Subobject X) (h : ∀ j i, B j ≤ Z i)
variable [∀ i, PreservesLimit (parallelPair (Z i).arrow 0) F]
  [∀ j, PreservesLimit (parallelPair (B j).arrow 0) F]
variable [PreservesLimit (WidePullbackShape.wideCospan X (fun i => (Z i : C))
  (fun i => (Z i).arrow)) F]
variable [HasCoproduct (fun j => (B j : C))] [HasCoproduct (fun j => F.obj (B j : C))]
variable [PreservesColimit (Discrete.functor (fun j => (B j : C))) F]
variable [PreservesColimit (parallelPair
  (factorThruImage (Subobject.familySumMap (fun j => (B j : C)) (fun j => (B j).arrow))) 0) F]
variable [PreservesLimit (parallelPair
  (image.ι (Subobject.familySumMap (fun j => (B j : C)) (fun j => (B j).arrow))) 0) F]

abbrev mappedCycles := Subobject.arrowIntersection (fun i => F.obj (Z i : C))
  (fun i => F.map (Z i).arrow)
abbrev mappedBoundaries := Subobject.arrowSum (fun j => F.obj (B j : C))
  (fun j => F.map (B j).arrow)

lemma mappedFamilyBoundaries_le_cycles : mappedBoundaries F B ≤ mappedCycles F Z := by
  apply Subobject.sum_le_intersection
  intro j i
  exact Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE (B j) (Z i) (h j i)))
    (by rw [← F.map_comp, Subobject.ofLE_arrow])

/-- The source cycles are their native monic-family intersection. -/
abbrev familyCycleTransport : F.obj ((⨅ i, Z i : Subobject X) : C) ≅ (mappedCycles F Z : D) := by
  simpa only [Subobject.arrowIntersection, Subobject.mk_arrow] using
    preservedIntersectionIso F (fun i => (Z i : C)) (fun i => (Z i).arrow)

/-- The source boundaries are their native monic-family coproduct image. -/
abbrev familyBoundaryTransport : F.obj ((⨆ j, B j : Subobject X) : C) ≅ (mappedBoundaries F B : D) := by
  simpa only [Subobject.arrowSum, Subobject.mk_arrow] using
    preservedFamilySumIso F (fun j => (B j : C)) (fun j => (B j).arrow)

lemma mappedFamilyInclusion_square :
    F.map (Subobject.ofLE _ _ (Subobject.sum_le_intersection B Z h)) ≫
        (familyCycleTransport F Z).hom =
      (familyBoundaryTransport F B).hom ≫
        Subobject.ofLE _ _ (mappedFamilyBoundaries_le_cycles F Z B h) := by
  apply (cancel_mono (mappedCycles F Z).arrow).1
  rw [Category.assoc]
  have hz := preservedIntersectionIso_base F (fun i => (Z i : C)) (fun i => (Z i).arrow)
  have hb := preservedFamilySumIso_arrow F (fun j => (B j : C)) (fun j => (B j).arrow)
  simp only [Subobject.arrowIntersection, Subobject.arrowSum, Subobject.mk_arrow] at hz hb
  rw [hz, ← F.map_comp, Subobject.ofLE_arrow]
  rw [Category.assoc, Subobject.ofLE_arrow, hb]

variable [PreservesColimit (parallelPair
  (Subobject.ofLE _ _ (Subobject.sum_le_intersection B Z h)) 0) F]

/-- The family quotient isomorphism is constructed from the actual two charts and one preserved cokernel. -/
def preservedFamilyQuotientIso :
    F.obj (cokernel (Subobject.ofLE _ _ (Subobject.sum_le_intersection B Z h))) ≅
      cokernel (Subobject.ofLE _ _ (mappedFamilyBoundaries_le_cycles F Z B h)) :=
  PreservesCokernel.iso F _ ≪≫
    cokernel.mapIso _ _ (familyBoundaryTransport F B) (familyCycleTransport F Z)
      (mappedFamilyInclusion_square F Z B h)

@[reassoc]
lemma preservedFamilyQuotientIso_π :
    F.map (cokernel.π (Subobject.ofLE _ _ (Subobject.sum_le_intersection B Z h))) ≫
        (preservedFamilyQuotientIso F Z B h).hom =
      (familyCycleTransport F Z).hom ≫
        cokernel.π (Subobject.ofLE _ _ (mappedFamilyBoundaries_le_cycles F Z B h)) := by
  rw [preservedFamilyQuotientIso, Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

end CategoryTheory.Functor
