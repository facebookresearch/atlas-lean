/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.ModelCategory.FunctorInjective.BoundedGenerators

/-!
# Comparing the native bounded factor with the stock chosen factor

Lift between the two actual factor squares at the initial arrow. Transport each
lift along two chosen invertible Arrow squares, retaining the two original factor
legs and the two original middle-map actions. This does not make independently
chosen lifts natural on all squares or identify the two records.
-/

set_option autoImplicit false

universe w u v uC vC uD vD

open CategoryTheory MorphismProperty HomotopicalAlgebra
open HomotopicalAlgebra.FunctorInjective

namespace BoundedStockComparisonClient

section Comparisons

variable {E : Type u} [Category.{v} E] {I : MorphismProperty E}
  {A B : FunctorialFactorizationData I.rlp.llp I.rlp}
  {p q r : Arrow E}

private structure MiddleComparison
    (A B : FunctorialFactorizationData I.rlp.llp I.rlp) (p : Arrow E) where
  middle : A.Z.obj p ⟶ B.Z.obj p
  left : A.i.app p ≫ middle = B.i.app p
  right : middle ≫ B.p.app p = A.p.app p

private noncomputable def compareAt
    (A B : FunctorialFactorizationData I.rlp.llp I.rlp) (p : Arrow E) :
    MiddleComparison A B p := by
  let sq : CommSq (B.i.app p) (A.i.app p) (B.p.app p) (A.p.app p) :=
    ⟨B.fac_app.trans A.fac_app.symm⟩
  let _ : HasLiftingProperty (A.i.app p) (B.p.app p) := A.hi p _ (B.hp p)
  let lift := (inferInstance : sq.HasLift).exists_lift.some
  exact ⟨lift.l, lift.fac_left, lift.fac_right⟩

private def moveComparison (c : MiddleComparison A B p) (e : p ≅ q) :
    MiddleComparison A B q where
  middle := A.Z.map e.inv ≫ c.middle ≫ B.Z.map e.hom
  left := by
    have hLeft : e.inv.left ≫ e.hom.left = 𝟙 q.left :=
      (Arrow.leftFunc.mapIso e).inv_hom_id
    have hSource : e.inv.left ≫ A.i.app p = A.i.app q ≫ A.Z.map e.inv :=
      A.i.naturality e.inv
    have hTarget : e.hom.left ≫ B.i.app q = B.i.app p ≫ B.Z.map e.hom :=
      B.i.naturality e.hom
    calc
      A.i.app q ≫ (A.Z.map e.inv ≫ c.middle ≫ B.Z.map e.hom) =
          (e.inv.left ≫ A.i.app p) ≫ c.middle ≫ B.Z.map e.hom := by
        rw [← Category.assoc, ← hSource]
      _ = e.inv.left ≫ (A.i.app p ≫ c.middle) ≫ B.Z.map e.hom := by
        simp only [Category.assoc]
      _ = e.inv.left ≫ (e.hom.left ≫ B.i.app q) := by
        rw [c.left, ← hTarget]
      _ = B.i.app q := by rw [← Category.assoc, hLeft, Category.id_comp]
  right := by
    have hRight : e.inv.right ≫ e.hom.right = 𝟙 q.right :=
      (Arrow.rightFunc.mapIso e).inv_hom_id
    have hSource : A.Z.map e.inv ≫ A.p.app p = A.p.app q ≫ e.inv.right :=
      A.p.naturality e.inv
    have hTarget : B.Z.map e.hom ≫ B.p.app q = B.p.app p ≫ e.hom.right :=
      B.p.naturality e.hom
    calc
      (A.Z.map e.inv ≫ c.middle ≫ B.Z.map e.hom) ≫ B.p.app q =
          A.Z.map e.inv ≫ (c.middle ≫ (B.Z.map e.hom ≫ B.p.app q)) := by
        simp only [Category.assoc]
      _ = A.Z.map e.inv ≫ ((c.middle ≫ B.p.app p) ≫ e.hom.right) := by
        rw [hTarget, Category.assoc]
      _ = (A.Z.map e.inv ≫ A.p.app p) ≫ e.hom.right := by
        rw [c.right, Category.assoc]
      _ = A.p.app q := by
        rw [hSource, Category.assoc, hRight]
        exact Category.comp_id (A.p.app q)

private theorem moveComparison_square (c : MiddleComparison A B p) (e : p ≅ q) :
    A.Z.map e.hom ≫ (moveComparison c e).middle = c.middle ≫ B.Z.map e.hom := by
  change A.Z.map e.hom ≫ (A.Z.map e.inv ≫ c.middle ≫ B.Z.map e.hom) = _
  have cancel : A.Z.map e.hom ≫ A.Z.map e.inv = 𝟙 (A.Z.obj p) :=
    (A.Z.mapIso e).hom_inv_id
  rw [← Category.assoc, cancel, Category.id_comp]

private theorem moveComparison_composite
    (c : MiddleComparison A B p) (e : p ≅ q) (f : q ≅ r) :
    A.Z.map (e.hom ≫ f.hom) ≫ (moveComparison (moveComparison c e) f).middle =
      c.middle ≫ B.Z.map (e.hom ≫ f.hom) := by
  calc
    A.Z.map (e.hom ≫ f.hom) ≫ (moveComparison (moveComparison c e) f).middle =
        A.Z.map e.hom ≫ (A.Z.map f.hom ≫ (moveComparison (moveComparison c e) f).middle) := by
      rw [A.Z.map_comp, Category.assoc]
    _ = A.Z.map e.hom ≫ ((moveComparison c e).middle ≫ B.Z.map f.hom) := by
      rw [moveComparison_square (moveComparison c e) f]
    _ = c.middle ≫ (B.Z.map e.hom ≫ B.Z.map f.hom) := by
      rw [← Category.assoc, moveComparison_square c e, Category.assoc]
    _ = c.middle ≫ B.Z.map (e.hom ≫ f.hom) := by rw [B.Z.map_comp]

end Comparisons

section ActualBoundedFamily

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] {S : Type w} [SmallCategory S]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (κLP : Cardinal.{w}) [Fact κLP.IsRegular]
  [IsCardinalLocallyPresentable C κLP] (s : D ≌ S)

example {p q r : Arrow (D ⥤ C)} (e : p ≅ q) (f : q ≅ r) (hne : p ≠ r) :
    let b := boundedConstruction d κLP s
    let I := b.family.generators
    let _ : I.HasSmallObjectArgument.{w} := b.hasSmallObjectArgument
    let native := b.factorization
    let stock := functorialFactorizationData I.rlp.llp I.rlp
    ∃ (forward : MiddleComparison native stock p) (backward : MiddleComparison stock native p),
      let forwardQ := moveComparison forward e
      let backwardQ := moveComparison backward e
      let forwardR := moveComparison forwardQ f
      let backwardR := moveComparison backwardQ f
      p ≠ r ∧
        native.Z.map e.hom ≫ forwardQ.middle = forward.middle ≫ stock.Z.map e.hom ∧
        stock.Z.map e.hom ≫ backwardQ.middle = backward.middle ≫ native.Z.map e.hom ∧
        native.Z.map f.hom ≫ forwardR.middle = forwardQ.middle ≫ stock.Z.map f.hom ∧
        stock.Z.map f.hom ≫ backwardR.middle = backwardQ.middle ≫ native.Z.map f.hom ∧
        native.Z.map (e.hom ≫ f.hom) ≫ forwardR.middle =
          forward.middle ≫ stock.Z.map (e.hom ≫ f.hom) ∧
        stock.Z.map (e.hom ≫ f.hom) ≫ backwardR.middle =
          backward.middle ≫ native.Z.map (e.hom ≫ f.hom) := by
  let b := boundedConstruction d κLP s
  let I := b.family.generators
  let _ : I.HasSmallObjectArgument.{w} := b.hasSmallObjectArgument
  let native := b.factorization
  let stock := functorialFactorizationData I.rlp.llp I.rlp
  let forward := compareAt native stock p
  let backward := compareAt stock native p
  exact ⟨forward, backward, hne,
    moveComparison_square forward e, moveComparison_square backward e,
    moveComparison_square (moveComparison forward e) f,
    moveComparison_square (moveComparison backward e) f,
    moveComparison_composite forward e f, moveComparison_composite backward e f⟩

end ActualBoundedFamily

end BoundedStockComparisonClient
