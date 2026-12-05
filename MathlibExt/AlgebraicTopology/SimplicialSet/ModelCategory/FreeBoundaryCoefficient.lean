/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated

/-!
# The original simplicial coefficient comparison for boundary products

Name the stock Kan class separately from any supplied model instance. If the latter has that
fibration class, its original generating J has the same right class. The exact boundary product
of an original label is then in the original left class.
-/

@[expose] public section

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet

namespace HomotopicalAlgebra.SSetBoundaryCoefficient

open scoped SSet.modelCategoryQuillen in
/-- The stock fibration class, fixed here independently of the supplied model structure. -/
abbrev stockKanFibrations : MorphismProperty SSet.{u} := fibrations SSet.{u}

/-- The actual stock class is the right class of the literal horn labels. -/
theorem stockKanFibrations_eq : stockKanFibrations.{u} = SSet.modelCategoryQuillen.J.rlp :=
  SSet.modelCategoryQuillen.fibrations_eq

/-- Compare the prescribed J of the actual supplied coefficient, not a replacement generator. -/
theorem originalJRlp_eq_stock [ModelCategory SSet.{u}] {κ : Cardinal.{w}}
    [Fact κ.IsRegular] [OrderBot κ.ord.ToType] (d : CofibrantGenerationData SSet.{u} κ)
    (hFib : fibrations SSet.{u} = stockKanFibrations) :
    d.J.rlp = SSet.modelCategoryQuillen.J.rlp :=
  d.J_rlp.trans (hFib.trans stockKanFibrations_eq)

/-- The stock chosen cylinder uses the original label and actual boundary inclusion. -/
abbrev coefficientBoundaryCylinder {A B : SSet.{u}} (a : A ⟶ B) (n : ℕ) :
    (curriedTensor SSet.{u}).PushoutObjObj a (SSet.boundary.{u} n).ι :=
  Functor.PushoutObjObj.ofHasPushout _ a (SSet.boundary n).ι

/-- The mixed coefficient theorem yields just the original left class. -/
theorem coefficientBoundary_left {J : MorphismProperty SSet.{u}} (j : J.toSet) (n : ℕ)
    (hKan : J.rlp = SSet.modelCategoryQuillen.J.rlp) :
    J.rlp.llp (coefficientBoundaryCylinder j.1.hom n).ι := by
  have h := J.le_llp_rlp _ j.2
  rw [hKan, ← SSet.anodyneExtensions_eq_llp_rlp] at h ⊢
  exact SSet.anodyneExtensions_pushoutObjObjι' (coefficientBoundaryCylinder j.1.hom n) h

/-- The point-set corner from the stock pullback object, without a model structure. -/
abbrev coefficientCorner {A B X Y : SSet.{u}} (a : A ⟶ B) (p : X ⟶ Y) :
    (internalHom (C := SSet.{u})).PullbackObjObj a p :=
  Functor.PullbackObjObj.ofHasPullback _ a p

/-- Both actual projections of the stock comparison are the expected input maps. -/
theorem coefficientCorner_legs {A B X Y : SSet.{u}} (a : A ⟶ B) (p : X ⟶ Y) :
    let c := coefficientCorner a p
    c.π ≫ c.fst = (MonoidalClosed.pre a).app X ∧ c.π ≫ c.snd = (ihom B).map p :=
  ⟨(coefficientCorner a p).π_fst, (coefficientCorner a p).π_snd⟩

end HomotopicalAlgebra.SSetBoundaryCoefficient
