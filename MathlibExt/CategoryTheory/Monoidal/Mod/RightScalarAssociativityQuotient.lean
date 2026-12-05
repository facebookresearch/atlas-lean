/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.RightScalarAssociativity

/-! # Read the original three-scalar associativity comparison on the balanced quotients -/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

universe u v

namespace CategoryTheory.Mod.RightScalarAdjunction

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction oppositeColimits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem free_insertion (S : C) [MonObj S] (X : C) :
    (MathlibExt.SpectraSource.freeModι (mop S) (mop X)).unmop =
      RightModuleFree.freeGenerator S X := by
  rw [MathlibExt.SpectraSource.freeModι_def]
  rfl

private theorem free_generator_naturality (S : C) [MonObj S] {X Y : C} (f : X ⟶ Y) :
    f ≫ RightModuleFree.freeGenerator S Y =
      RightModuleFree.freeGenerator S X ≫ (RightModuleFree.freeMap S f).hom := by
  let i (Z : C) := (MathlibExt.SpectraSource.freeModι (mop S) (mop Z)).unmop
  let k := (RightModuleFree.freeMap S f).hom
  have h : f ≫ i Y = i X ≫ k :=
    congrArg Quiver.Hom.unmop (MathlibExt.SpectraSource.freeModι_naturality (mop S) f.mop)
  exact (congrArg (fun g => f ≫ g) (free_insertion S Y)).symm.trans
    (h.trans (congrArg (fun g => g ≫ k) (free_insertion S X)))

private theorem free_arrow_ext (S : C) [MonObj S] {X : C} {Y : RightCarrier S}
    {f g : RightModuleFree.freeObject S X ⟶ Y}
    (h : RightModuleFree.freeGenerator S X ≫ f.hom = RightModuleFree.freeGenerator S X ≫ g.hom) :
    f = g := by
  let hF := RightModuleFree.freeHomEquiv_toFun S X Y
  apply (RightModuleFree.freeHomEquiv S X Y).injective
  exact (congrFun hF f).trans (h.trans (congrFun hF g).symm)

variable {A B T U : C} [MonObj A] [MonObj B] [MonObj T] [MonObj U]
  (p : A ⟶ B) [IsMonHom p] [HasColimitsOfSize.{0, 0} (RightCarrier B)]

/-- Insertion into the original free module followed by the literal balanced quotient. -/
abbrev quotientInsertion (M : RightCarrier A) : M.X ⟶ ((induction p).obj M).X :=
  RightModuleFree.freeGenerator B M.X ≫ (quotient p M).hom

/-- The original unit really is the insertion through the original quotient leg. -/
theorem quotientInsertion_eq_unit (M : RightCarrier A) :
    quotientInsertion p M = ((adjunction p).unit.app M).hom := by
  let X := (wrapper A).inverse.obj M
  let i := MathlibExt.SpectraSource.freeModι (mop B) X.X
  have h : (ExtensionOfScalars.generator p.mop X).unmop = i.unmop ≫ (quotient p M).hom := rfl
  exact (congrArg (fun f => f ≫ (quotient p M).hom) (free_insertion B M.X).symm).trans
    (h.symm.trans (unit_hom p M).symm)

variable (q : B ⟶ T) [IsMonHom q] [HasColimitsOfSize.{0, 0} (RightCarrier T)]

/-- The literal pair of quotient legs descends through the canonical compositor as a
whole module map, not merely after taking the underlying carrier generators. -/
theorem quotient_comp (M : RightCarrier A) :
    RightModuleFree.freeMap T (quotientInsertion p M) ≫ quotient q ((induction p).obj M) ≫
      (inductionComp p q).hom.app M = quotient (p ≫ q) M := by
  let N := (induction p).obj M
  let g := quotientInsertion p M
  let f := (RightModuleFree.freeMap T g).hom
  let a := RightModuleFree.freeGenerator T M.X
  let b := RightModuleFree.freeGenerator T N.X
  let u := (quotient q N).hom
  let t := ((inductionComp p q).hom.app M).hom
  let w := (quotient (p ≫ q) M).hom
  have h : g ≫ (b ≫ u) ≫ t = a ≫ w :=
    (congrArg₂ (fun m n => m ≫ n ≫ t)
      (quotientInsertion_eq_unit p M) (quotientInsertion_eq_unit q N)).trans
      ((inductionComp_generator p q M).trans (quotientInsertion_eq_unit (p ≫ q) M).symm)
  apply free_arrow_ext T
  change a ≫ (f ≫ u ≫ t) = a ≫ w
  exact (Category.assoc a f (u ≫ t)).symm.trans
    ((congrArg (fun k => k ≫ u ≫ t) (free_generator_naturality T g).symm).trans
      ((Category.assoc g b (u ≫ t)).trans
        ((congrArg (fun k => g ≫ k) (Category.assoc b u t).symm).trans h)))

variable (r : T ⟶ U) [IsMonHom r] [HasColimitsOfSize.{0, 0} (RightCarrier U)]

/-- The actual triple quotient from the final free object, with all successive choices kept:
insert through the first and second quotients, then apply the third's whole quotient map. -/
def tripleQuotient (M : RightCarrier A) : RightModuleFree.freeObject U M.X ⟶
    ((induction p ⋙ induction q) ⋙ induction r).obj M :=
  RightModuleFree.freeMap U (quotientInsertion p M) ≫
    RightModuleFree.freeMap U (quotientInsertion q ((induction p).obj M)) ≫
      quotient r ((induction p ⋙ induction q).obj M)

/-- The right-associated route preserves the actual original quotient arrow. -/
theorem tripleQuotient_right (M : RightCarrier A) :
    tripleQuotient p q r M ≫ (inductionAssocRight p q r).app M = quotient (p ≫ q ≫ r) M := by
  let N := (induction p).obj M
  let f := RightModuleFree.freeMap U (quotientInsertion p M)
  let g := RightModuleFree.freeMap U (quotientInsertion q N)
  let h := quotient r ((induction q).obj N)
  let k := (inductionComp q r).hom.app N
  let l := (inductionComp p (q ≫ r)).hom.app M
  change (f ≫ g ≫ h) ≫ (𝟙 _ ≫ k ≫ l) = _
  have cancelId : (𝟙 _ ≫ k ≫ l) = k ≫ l := Category.id_comp _
  exact (congrArg (fun z => (f ≫ g ≫ h) ≫ z) cancelId).trans
    ((Category.assoc f (g ≫ h) (k ≫ l)).trans
      ((congrArg (fun z => f ≫ z) ((Category.assoc (g ≫ h) k l).symm.trans
        (congrArg (fun z => z ≫ l) (Category.assoc g h k)))).trans
        ((congrArg (fun z => f ≫ z ≫ l) (quotient_comp q r N)).trans
          (quotient_comp p (q ≫ r) M))))

/-- The left-associated route with the genuine scalar-associativity transport gives exactly
the same quotient arrow. -/
theorem tripleQuotient_left (M : RightCarrier A) :
    tripleQuotient p q r M ≫ (inductionAssocLeft p q r).app M = quotient (p ≫ q ≫ r) M :=
  (congrArg (fun k => tripleQuotient p q r M ≫ k)
    (congr_app (induction_associativity p q r) M)).trans
    (tripleQuotient_right p q r M)

/-- On an arbitrary original module arrow, both literal three-quotient paths equal the
original direct quotient after the actual final free map on the input arrow. -/
theorem tripleQuotient_onArrow {M N : RightCarrier A} (f : M ⟶ N) :
    let L := (induction p ⋙ induction q) ⋙ induction r
    let g := RightModuleFree.freeMap U f.hom ≫ quotient (p ≫ q ≫ r) N
    (tripleQuotient p q r M ≫ L.map f ≫ (inductionAssocLeft p q r).app N = g) ∧
      (tripleQuotient p q r M ≫ L.map f ≫ (inductionAssocRight p q r).app N = g) := by
  let F := induction (p ≫ q ≫ r)
  have h (c : (induction p ⋙ induction q) ⋙ induction r ⟶ F)
      (hc : tripleQuotient p q r M ≫ c.app M = quotient (p ≫ q ≫ r) M) :
      tripleQuotient p q r M ≫ ((induction p ⋙ induction q) ⋙ induction r).map f ≫ c.app N =
        RightModuleFree.freeMap U f.hom ≫ quotient (p ≫ q ≫ r) N :=
    (congrArg (fun k => tripleQuotient p q r M ≫ k) (c.naturality f)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ F.map f) hc).trans
        (induction_map_quotient (p ≫ q ≫ r) f)))
  exact ⟨h _ (tripleQuotient_left p q r M), h _ (tripleQuotient_right p q r M)⟩

end CategoryTheory.Mod.RightScalarAdjunction
