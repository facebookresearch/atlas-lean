/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.GeneratedReplacementConstruction

/-!
# Natural comparisons with retained replacement choices

The comparison accepts complete existing choices only after their construction.
It changes no object, map, factor, counit or unit of either choice. Applying the
second replacement to the first gives a natural weak span for Q and a natural
weak cospan for R, compatible with both original augmentations.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe u v

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.GeneratedFunctorialReplacements.Data

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  (d e : GeneratedFunctorialReplacements.Data (C := C))

/-- The second original counit compares the common cofibrant choice with the first. -/
def qComparisonLeft : d.Q ⋙ e.Q ⟶ d.Q :=
  Functor.whiskerLeft d.Q e.q ≫ d.Q.rightUnitor.hom

/-- The second original Q acts on the first counit to compare with the second choice. -/
def qComparisonRight : d.Q ⋙ e.Q ⟶ e.Q :=
  Functor.whiskerRight d.q e.Q ≫ e.Q.leftUnitor.hom

/-- The left comparison retains the second original counit component. -/
theorem qComparisonLeft_app (X : C) :
    (qComparisonLeft d e).app X = e.q.app (d.Q.obj X) := by
  change e.q.app (d.Q.obj X) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The right comparison retains the second original Q map of the first counit. -/
theorem qComparisonRight_app (X : C) :
    (qComparisonRight d e).app X = e.Q.map (d.q.app X) := by
  change e.Q.map (d.q.app X) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The left comparison is weak by the original second counit. -/
theorem qComparisonLeft_weak (X : C) :
    weakEquivalences C ((qComparisonLeft d e).app X) := by
  rw [qComparisonLeft_app]
  exact (e.q_trivialFibration (d.Q.obj X)).2

/-- The right comparison is weak by the proved weak preservation of the original Q. -/
theorem qComparisonRight_weak (X : C) :
    weakEquivalences C ((qComparisonRight d e).app X) := by
  rw [qComparisonRight_app]
  exact e.q_map_weak (d.q.app X) (d.q_trivialFibration X).2

/-- Both complete original counits agree through the same natural comparison span. -/
theorem qComparison_counits :
    qComparisonLeft d e ≫ d.q = qComparisonRight d e ≫ e.q := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, qComparisonLeft_app, qComparisonRight_app]
  exact (e.q.naturality (d.q.app X)).symm

/-- The comparison center is cofibrant in the original model. -/
theorem qComparison_isCofibrant (X : C) : IsCofibrant ((d.Q ⋙ e.Q).obj X) :=
  e.q_cofibrant (d.Q.obj X)

/-- Every original input morphism commutes with the left Q comparison. -/
theorem qComparisonLeft_naturality {X Y : C} (f : X ⟶ Y) :
    (d.Q ⋙ e.Q).map f ≫ (qComparisonLeft d e).app Y =
      (qComparisonLeft d e).app X ≫ d.Q.map f :=
  (qComparisonLeft d e).naturality f

/-- Every original input morphism commutes with the right Q comparison. -/
theorem qComparisonRight_naturality {X Y : C} (f : X ⟶ Y) :
    (d.Q ⋙ e.Q).map f ≫ (qComparisonRight d e).app Y =
      (qComparisonRight d e).app X ≫ e.Q.map f :=
  (qComparisonRight d e).naturality f

/-- The second original unit compares the first fibrant choice to the common center. -/
def rComparisonLeft : d.R ⟶ d.R ⋙ e.R :=
  d.R.rightUnitor.inv ≫ Functor.whiskerLeft d.R e.r

/-- The second original R acts on the first unit to give the other cospan leg. -/
def rComparisonRight : e.R ⟶ d.R ⋙ e.R :=
  e.R.leftUnitor.inv ≫ Functor.whiskerRight d.r e.R

/-- The left comparison retains the second original unit component. -/
theorem rComparisonLeft_app (X : C) :
    (rComparisonLeft d e).app X = e.r.app (d.R.obj X) := by
  change 𝟙 _ ≫ e.r.app (d.R.obj X) = _
  exact Category.id_comp _

/-- The right comparison retains the second original R map of the first unit. -/
theorem rComparisonRight_app (X : C) :
    (rComparisonRight d e).app X = e.R.map (d.r.app X) := by
  change 𝟙 _ ≫ e.R.map (d.r.app X) = _
  exact Category.id_comp _

/-- The left comparison is weak by the original second unit. -/
theorem rComparisonLeft_weak (X : C) :
    weakEquivalences C ((rComparisonLeft d e).app X) := by
  rw [rComparisonLeft_app]
  exact (e.r_trivialCofibration (d.R.obj X)).2

/-- The right comparison is weak by the proved weak preservation of the original R. -/
theorem rComparisonRight_weak (X : C) :
    weakEquivalences C ((rComparisonRight d e).app X) := by
  rw [rComparisonRight_app]
  exact e.r_map_weak (d.r.app X) (d.r_trivialCofibration X).2

/-- Both complete original units agree through the same natural comparison cospan. -/
theorem rComparison_units :
    d.r ≫ rComparisonLeft d e = e.r ≫ rComparisonRight d e := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, rComparisonLeft_app, rComparisonRight_app]
  exact e.r.naturality (d.r.app X)

/-- The comparison center is fibrant in the original model. -/
theorem rComparison_isFibrant (X : C) : IsFibrant ((d.R ⋙ e.R).obj X) :=
  e.r_fibrant (d.R.obj X)

/-- Every original input morphism commutes with the left R comparison. -/
theorem rComparisonLeft_naturality {X Y : C} (f : X ⟶ Y) :
    d.R.map f ≫ (rComparisonLeft d e).app Y =
      (rComparisonLeft d e).app X ≫ (d.R ⋙ e.R).map f :=
  (rComparisonLeft d e).naturality f

/-- Every original input morphism commutes with the right R comparison. -/
theorem rComparisonRight_naturality {X Y : C} (f : X ⟶ Y) :
    e.R.map f ≫ (rComparisonRight d e).app Y =
      (rComparisonRight d e).app X ≫ (d.R ⋙ e.R).map f :=
  (rComparisonRight d e).naturality f

end HomotopicalAlgebra.GeneratedFunctorialReplacements.Data
