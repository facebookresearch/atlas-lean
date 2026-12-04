/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import MathlibExt.CategoryTheory.Enriched.FunctorCategory

/-!
# Original replacement Hom words as genuine enriched-functor morphisms

The ordinary representative `q_X ≫ h ≫ r_Y` is a morphism in the category whose
arrows are genuine unit-graded transformations. Its components and naturality
therefore retain the entire enriched index Hom object. The two ordinary
variance equations use the original Q and R functor maps and the original q/r
naturality squares.

This is a readback of ordinary Hom representatives. It does not infer an
arbitrary-grade enriched adjunction from an ordinary derived adjunction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v uA

open CategoryTheory MonoidalCategory
open scoped MonoidalClosed

namespace HomotopicalAlgebra.ReplacementEnrichedHomWord

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [BraidedCategory V] [MonoidalClosed V]
  {A : Type uA} [EnrichedCategory V A]
  [ModelCategory (EnrichedFunctorCat V A)]
  (qc : CofibrantReplacementData (C := EnrichedFunctorCat V A))
  (rc : FibrantReplacementData (C := EnrichedFunctorCat V A))

/-- The original replacement representative, with its unchanged source and target maps. -/
def word {X Y : EnrichedFunctorCat V A} (h : X ⟶ Y) : qc.Q.obj X ⟶ rc.R.obj Y :=
  qc.q.app X ≫ h ≫ rc.r.app Y

/-- Every component is exactly the ordinary q, Hom representative and r composite. -/
theorem word_component {X Y : EnrichedFunctorCat V A} (h : X ⟶ Y) (a : A) :
    EnrichedFunctorCat.component (word qc rc h) a =
      EnrichedFunctorCat.component (qc.q.app X) a ≫
        EnrichedFunctorCat.component h a ≫ EnrichedFunctorCat.component (rc.r.app Y) a := by
  simp only [word, EnrichedFunctorCat.component_comp]

/-- The same representative satisfies naturality on the full enriched index Hom object. -/
theorem word_uncurriedNaturality {X Y : EnrichedFunctorCat V A} (h : X ⟶ Y) (a b : A) :
    MonoidalClosed.uncurry ((qc.Q.obj X).toEnrichedFunctor.map a b) ≫
        EnrichedFunctorCat.component (word qc rc h) b =
      (EnrichedFunctorCat.component (word qc rc h) a ⊗ₘ 𝟙 (a ⟶[V] b)) ≫
        MonoidalClosed.uncurry ((rc.R.obj Y).toEnrichedFunctor.map a b) :=
  GradedNatTrans.uncurriedNaturality (word qc rc h) a b

/-- The source variance is the original Q map and the original q naturality equation. -/
theorem word_source {X X' Y : EnrichedFunctorCat V A} (f : X ⟶ X') (h : X' ⟶ Y) :
    qc.Q.map f ≫ word qc rc h = word qc rc (f ≫ h) := by
  have hId : (𝟭 (EnrichedFunctorCat V A)).map f = f := rfl
  have hn := qc.q.naturality f
  rw [hId] at hn
  simpa only [word, Category.assoc] using
    congrArg (fun a => a ≫ h ≫ rc.r.app Y) hn

/-- The target variance is the original R map and the original r naturality equation. -/
theorem word_target {X Y Y' : EnrichedFunctorCat V A} (h : X ⟶ Y) (g : Y ⟶ Y') :
    word qc rc h ≫ rc.R.map g = word qc rc (h ≫ g) := by
  have hId : (𝟭 (EnrichedFunctorCat V A)).map g = g := rfl
  have hn := rc.r.naturality g
  rw [hId] at hn
  simpa only [word, Category.assoc] using
    (congrArg (fun a => qc.q.app X ≫ h ≫ a) hn).symm

/-- Both variables retain their original mixed composition equation. -/
theorem word_both {X X' Y Y' : EnrichedFunctorCat V A}
    (f : X ⟶ X') (h : X' ⟶ Y) (g : Y ⟶ Y') :
    qc.Q.map f ≫ word qc rc h ≫ rc.R.map g = word qc rc (f ≫ h ≫ g) := by
  rw [← Category.assoc, word_source, word_target]
  simp only [Category.assoc]

end HomotopicalAlgebra.ReplacementEnrichedHomWord
