/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData

/-!
# Weak comparison maps between replacement functors

Two cofibrant replacement functors have a natural weak comparison span
with center `Q₁ ⋙ Q₂`. Two fibrant replacement functors have a natural weak
comparison cospan with center `R₁ ⋙ R₂`. The maps are compatible with the
replacement counits and units, respectively.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe uC vC

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]

namespace CofibrantReplacementData

variable (d e : CofibrantReplacementData (C := C))

/-- The counit of the second replacement maps the composite to the first replacement. -/
def qComparisonLeft : d.Q ⋙ e.Q ⟶ d.Q :=
  Functor.whiskerLeft d.Q e.q ≫ d.Q.rightUnitor.hom

/-- The second replacement applied to the first counit maps the composite
to the second replacement. -/
def qComparisonRight : d.Q ⋙ e.Q ⟶ e.Q :=
  Functor.whiskerRight d.q e.Q ≫ e.Q.leftUnitor.hom

/-- The left comparison component is the second counit evaluated at the first replacement. -/
theorem Q_comparison_left_app (X : C) :
    (qComparisonLeft d e).app X = e.q.app (d.Q.obj X) := by
  change e.q.app (d.Q.obj X) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The right comparison component is the second functor applied to the first counit. -/
theorem Q_comparison_right_app (X : C) :
    (qComparisonRight d e).app X = e.Q.map (d.q.app X) := by
  change e.Q.map (d.q.app X) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Every component of the left comparison is a weak equivalence. -/
theorem Q_comparison_left_weak (X : C) :
    weakEquivalences C ((qComparisonLeft d e).app X) := by
  rw [Q_comparison_left_app]
  exact (e.q_trivialFibration (d.Q.obj X)).2

/-- Every component of the right comparison is a weak equivalence. -/
theorem Q_comparison_right_weak (X : C) :
    weakEquivalences C ((qComparisonRight d e).app X) := by
  rw [Q_comparison_right_app]
  exact e.q_map_weak (d.q.app X) (d.q_trivialFibration X).2

/-- The comparison span commutes with the replacement counits. -/
theorem Q_comparison_counits :
    qComparisonLeft d e ≫ d.q = qComparisonRight d e ≫ e.q := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, Q_comparison_left_app, Q_comparison_right_app]
  exact (e.q.naturality (d.q.app X)).symm

/-- Every object of the comparison center is cofibrant. -/
theorem Q_comparison_center_isCofibrant (X : C) :
    IsCofibrant ((d.Q ⋙ e.Q).obj X) := e.q_cofibrant (d.Q.obj X)

end CofibrantReplacementData

namespace FibrantReplacementData

variable (d e : FibrantReplacementData (C := C))

/-- The second unit maps the first replacement to the composite replacement. -/
def rComparisonLeft : d.R ⟶ d.R ⋙ e.R :=
  d.R.rightUnitor.inv ≫ Functor.whiskerLeft d.R e.r

/-- The second functor applied to the first unit maps the second replacement to the composite. -/
def rComparisonRight : e.R ⟶ d.R ⋙ e.R :=
  e.R.leftUnitor.inv ≫ Functor.whiskerRight d.r e.R

/-- The left comparison component is the second unit evaluated at the first replacement. -/
theorem R_comparison_left_app (X : C) :
    (rComparisonLeft d e).app X = e.r.app (d.R.obj X) := by
  change 𝟙 _ ≫ e.r.app (d.R.obj X) = _
  exact Category.id_comp _

/-- The right comparison component is the second functor applied to the first unit. -/
theorem R_comparison_right_app (X : C) :
    (rComparisonRight d e).app X = e.R.map (d.r.app X) := by
  change 𝟙 _ ≫ e.R.map (d.r.app X) = _
  exact Category.id_comp _

/-- Every component of the left comparison is a weak equivalence. -/
theorem R_comparison_left_weak (X : C) :
    weakEquivalences C ((rComparisonLeft d e).app X) := by
  rw [R_comparison_left_app]
  exact (e.r_trivialCofibration (d.R.obj X)).2

/-- Every component of the right comparison is a weak equivalence. -/
theorem R_comparison_right_weak (X : C) :
    weakEquivalences C ((rComparisonRight d e).app X) := by
  rw [R_comparison_right_app]
  exact e.r_map_weak (d.r.app X) (d.r_trivialCofibration X).2

/-- The comparison cospan commutes with the replacement units. -/
theorem R_comparison_units :
    d.r ≫ rComparisonLeft d e = e.r ≫ rComparisonRight d e := by
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, R_comparison_left_app, R_comparison_right_app]
  exact e.r.naturality (d.r.app X)

/-- Every object of the comparison center is fibrant. -/
theorem R_comparison_center_isFibrant (X : C) :
    IsFibrant ((d.R ⋙ e.R).obj X) := e.r_fibrant (d.R.obj X)

end FibrantReplacementData
end HomotopicalAlgebra
