/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceHom
public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementHomComparison
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# The full original Hom functions for the chosen derived tensor adjunction

These bijections use the actual Q tensor source, R target, ordinary Quillen
Hom functions and both original projection comparisons. All three original
variables are retained. Parameter naturality of the ordinary Hom function
is proved from actual cofibrant/fibrant representatives and original currying.

Source: Hovey, *Model Categories*, Proposition 4.3.1.
-/

@[expose] public section


set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty Functor Opposite
open scoped MonoidalCategory MonoidalClosed

namespace HomotopicalAlgebra.DerivedTensorSourceAdjunctionSource

variable {C : Type u} [Category.{v} C] [ModelCategory C]

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

open DerivedTensorSource ChosenReplacementDerivedAdjunction

/-- The chosen Q counit gives its literal natural projection isomorphism. -/
def qProjectionIso (q : CofibrantReplacementData (C := C)) : q.Q ⋙ π ≅ π := by
  let : ∀ X, IsIso ((whiskerRight q.q π).app X) := by
    intro X
    change IsIso ((π).map (q.q.app X))
    exact Localization.inverts π (weakEquivalences C) _ (q.q_trivialFibration X).2
  let : IsIso (whiskerRight q.q π) := NatIso.isIso_of_isIso_app _
  exact asIso (whiskerRight q.q π) ≪≫ (π).leftUnitor

/-- The chosen R unit gives its literal natural projection isomorphism. -/
def rProjectionIso (r : FibrantReplacementData (C := C)) : π ≅ r.R ⋙ π := by
  let : ∀ X, IsIso ((whiskerRight r.r π).app X) := by
    intro X
    change IsIso ((π).map (r.r.app X))
    exact Localization.inverts π (weakEquivalences C) _ (r.r_trivialCofibration X).2
  let : IsIso (whiskerRight r.r π) := NatIso.isIso_of_isIso_app _
  exact (π).leftUnitor.symm ≪≫ asIso (whiskerRight r.r π)

/-- The chosen derived adjunction induces the full ordinary Hom equivalence at every cofibrant
source and fibrant target, using the actual left and right comparisons. -/
def ordinaryHomEquiv {L R : C ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
    (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := C))
    (A B : C) [IsCofibrant A] [IsFibrant B] :
    ((π).obj (L.obj A) ⟶ (π).obj B) ≃ ((π).obj A ⟶ (π).obj (R.obj B)) := by
  let : IsIso ((leftComparison adj q).app A) := leftComparison_isIso adj q A
  let : IsIso ((rightComparison adj r).app B) := rightComparison_isIso adj r B
  exact (Iso.homCongr (asIso ((leftComparison adj q).app A)).symm (Iso.refl _)).trans
    (((chosenAdjunction adj q r).homEquiv ((π).obj A) ((π).obj B)).trans
      (Iso.homCongr (Iso.refl _) (asIso ((rightComparison adj r).app B)).symm))

/-- The ordinary Hom equivalence agrees with the original adjunct on every original map. -/
theorem ordinaryHomEquiv_map {L R : C ⥤ C} (adj : L ⊣ R)
    [adj.IsQuillenAdjunction] (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (A B : C) [IsCofibrant A] [IsFibrant B]
    (f : L.obj A ⟶ B) :
    ordinaryHomEquiv adj q r A B ((π).map f) = (π).map (adj.homEquiv A B f) := by
  let : IsIso ((leftComparison adj q).app A) := leftComparison_isIso adj q A
  let : IsIso ((rightComparison adj r).app B) := rightComparison_isIso adj r B
  change 𝟙 _ ≫ (chosenAdjunction adj q r).homEquiv ((π).obj A) ((π).obj B)
      ((leftComparison adj q).app A ≫ (π).map f ≫ 𝟙 _) ≫
        inv ((rightComparison adj r).app B) = _
  rw [Category.comp_id, Category.id_comp]
  rw [homEquiv_source_map]
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable [MonoidalCategory C] [DerivedTensorSource.TensorCriteria C] [SymmetricCategory C]
  [MonoidalClosed C] [IsClosedSymmetricMonoidalModelCategory C]

omit [DerivedTensorSource.TensorCriteria C] in
/-- The full original ordinary-Ho tensor-Hom function is natural in the original cofibrant tensor
parameter. -/
theorem ordinaryHom_parameter (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) {A A' : C} (f : A ⟶ A') [IsCofibrant A] [IsCofibrant A']
    (B : C) [IsCofibrant B] (Z : C) [IsFibrant Z]
    (g : (π).obj (A' ⊗ B) ⟶ (π).obj Z) :
    letI : (ihom.adjunction A).IsQuillenAdjunction :=
      (inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom
        |>.ihomAdjunction_isQuillenAdjunction A
    letI : (ihom.adjunction A').IsQuillenAdjunction :=
      (inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom
        |>.ihomAdjunction_isQuillenAdjunction A'
    ordinaryHomEquiv (ihom.adjunction A) q r B Z ((π).map (f ▷ B) ≫ g) =
      ordinaryHomEquiv (ihom.adjunction A') q r B Z g ≫
        (π).map ((MonoidalClosed.pre f).app Z) := by
  let pp := (inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom
  let _ : (ihom.adjunction A).IsQuillenAdjunction := pp.ihomAdjunction_isQuillenAdjunction A
  let _ : (ihom.adjunction A').IsQuillenAdjunction := pp.ihomAdjunction_isQuillenAdjunction A'
  let _ : IsCofibrant (A' ⊗ B) := pp.isCofibrant_tensorObj A' B
  obtain ⟨h, hh⟩ := map_surjective_of_isLocalization π (A' ⊗ B) Z g
  rw [← hh, ← (π).map_comp, ordinaryHomEquiv_map, ordinaryHomEquiv_map]
  change (π).map (MonoidalClosed.curry ((f ▷ B) ≫ h)) =
    (π).map (MonoidalClosed.curry h) ≫ (π).map ((MonoidalClosed.pre f).app Z)
  rw [← (π).map_comp, MonoidalClosed.curry_pre_app]

/-- The original tensor-Hom bijection is evaluated on the exact same chosen Q sources and R
target. -/
def originalHomEquiv (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X Y Z : C) :
    ((π).obj (q.Q.obj X ⊗ q.Q.obj Y) ⟶ (π).obj (r.R.obj Z)) ≃
      ((π).obj (q.Q.obj Y) ⟶ (π).obj ((ihom (q.Q.obj X)).obj (r.R.obj Z))) := by
  let _ : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let _ : IsCofibrant (q.Q.obj Y) := q.q_cofibrant Y
  let _ : IsFibrant (r.R.obj Z) := r.r_fibrant Z
  let _ : (ihom.adjunction (q.Q.obj X)).IsQuillenAdjunction :=
    (inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom
      |>.ihomAdjunction_isQuillenAdjunction _
  exact ordinaryHomEquiv (ihom.adjunction (q.Q.obj X)) q r (q.Q.obj Y) (r.R.obj Z)

/-- The full represented derived Hom equivalence is constructed from both
original replacements and original Hom functions. -/
def representedHomEquiv (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X Y Z : C) :
    (((tensor q).obj ((π).obj X)).obj ((π).obj Y) ⟶ (π).obj Z) ≃
      ((π).obj Y ⟶ ((derivedInternalHom q r).obj (op ((π).obj X))).obj ((π).obj Z)) :=
  ((Iso.homCongr (comparison q X Y) ((rProjectionIso r).app Z)).trans
    (originalHomEquiv q r X Y Z)).trans
      (Iso.homCongr ((qProjectionIso q).app Y) (homComparison q r X Z).symm)

/-- The actual forward function retains both Q/R projection maps and the complete original
ordinary adjunct. -/
theorem representedHomEquiv_apply (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X Y Z : C)
    (f : ((tensor q).obj ((π).obj X)).obj ((π).obj Y) ⟶ (π).obj Z) :
    representedHomEquiv q r X Y Z f =
      (qProjectionIso q).inv.app Y ≫
        originalHomEquiv q r X Y Z ((comparison q X Y).inv ≫ f ≫ (rProjectionIso r).hom.app Z) ≫
        (homComparison q r X Z).inv := rfl

omit [DerivedTensorSource.TensorCriteria C] in
/-- The original Q/R ordinary adjunct retains every original second-variable map. -/
theorem originalHomEquiv_source (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X : C)
    {Y Y' : C} (f : Y ⟶ Y') (Z : C)
    (g : (π).obj (q.Q.obj X ⊗ q.Q.obj Y') ⟶ (π).obj (r.R.obj Z)) :
    originalHomEquiv q r X Y Z ((π).map (q.Q.obj X ◁ q.Q.map f) ≫ g) =
      (π).map (q.Q.map f) ≫ originalHomEquiv q r X Y' Z g := by
  let _ : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let _ : IsCofibrant (q.Q.obj Y) := q.q_cofibrant Y
  let _ : IsCofibrant (q.Q.obj Y') := q.q_cofibrant Y'
  let _ : IsFibrant (r.R.obj Z) := r.r_fibrant Z
  let _ : (ihom.adjunction (q.Q.obj X)).IsQuillenAdjunction :=
    (inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom
      |>.ihomAdjunction_isQuillenAdjunction _
  let A := ihom.adjunction (q.Q.obj X)
  let : IsCofibrant (q.Q.obj X ⊗ q.Q.obj Y') :=
    MonoidalPushoutProductAxiom.isCofibrant_tensorObj
      (inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom _ _
  obtain ⟨k, hk⟩ := map_surjective_of_isLocalization π
    (q.Q.obj X ⊗ q.Q.obj Y') (r.R.obj Z) g
  rw [← hk, ← (π).map_comp]
  change ordinaryHomEquiv A q r (q.Q.obj Y) (r.R.obj Z)
      ((π).map ((q.Q.obj X ◁ q.Q.map f) ≫ k)) =
    (π).map (q.Q.map f) ≫ ordinaryHomEquiv A q r (q.Q.obj Y') (r.R.obj Z) ((π).map k)
  rw [ordinaryHomEquiv_map, ordinaryHomEquiv_map, ← (π).map_comp]
  exact (π).congr_map (A.homEquiv_naturality_left (q.Q.map f) k)

omit [DerivedTensorSource.TensorCriteria C] in
/-- The original ordinary adjunct retains every original fibrant target map. -/
theorem originalHomEquiv_target (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X Y : C)
    {Z Z' : C} (f : Z ⟶ Z') (g : (π).obj (q.Q.obj X ⊗ q.Q.obj Y) ⟶ (π).obj (r.R.obj Z)) :
    originalHomEquiv q r X Y Z' (g ≫ (π).map (r.R.map f)) =
      originalHomEquiv q r X Y Z g ≫ (π).map ((ihom (q.Q.obj X)).map (r.R.map f)) := by
  let _ : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let _ : IsCofibrant (q.Q.obj Y) := q.q_cofibrant Y
  let _ : IsFibrant (r.R.obj Z) := r.r_fibrant Z
  let _ : IsFibrant (r.R.obj Z') := r.r_fibrant Z'
  let _ : (ihom.adjunction (q.Q.obj X)).IsQuillenAdjunction :=
    (inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom
      |>.ihomAdjunction_isQuillenAdjunction _
  let A := ihom.adjunction (q.Q.obj X)
  let : IsCofibrant (q.Q.obj X ⊗ q.Q.obj Y) :=
    MonoidalPushoutProductAxiom.isCofibrant_tensorObj
      (inferInstance : IsClosedSymmetricMonoidalModelCategory C).toMonoidalPushoutProductAxiom _ _
  obtain ⟨k, hk⟩ := map_surjective_of_isLocalization π
    (q.Q.obj X ⊗ q.Q.obj Y) (r.R.obj Z) g
  rw [← hk, ← (π).map_comp]
  change ordinaryHomEquiv A q r (q.Q.obj Y) (r.R.obj Z')
      ((π).map (k ≫ r.R.map f)) =
    ordinaryHomEquiv A q r (q.Q.obj Y) (r.R.obj Z) ((π).map k) ≫
      (π).map ((ihom (q.Q.obj X)).map (r.R.map f))
  rw [ordinaryHomEquiv_map, ordinaryHomEquiv_map, ← (π).map_comp]
  exact (π).congr_map (A.homEquiv_naturality_right k (r.R.map f))

omit [DerivedTensorSource.TensorCriteria C] in
/-- The exact original ordinary parameter naturality holds for every original Q-source map. -/
theorem originalHomEquiv_parameter (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C))
    {X X' : C} (f : X ⟶ X') (Y Z : C)
    (g : (π).obj (q.Q.obj X' ⊗ q.Q.obj Y) ⟶ (π).obj (r.R.obj Z)) :
    originalHomEquiv q r X Y Z ((π).map (q.Q.map f ▷ q.Q.obj Y) ≫ g) =
      originalHomEquiv q r X' Y Z g ≫
        (π).map ((MonoidalClosed.pre (q.Q.map f)).app (r.R.obj Z)) := by
  let _ : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let _ : IsCofibrant (q.Q.obj X') := q.q_cofibrant X'
  let _ : IsCofibrant (q.Q.obj Y) := q.q_cofibrant Y
  let _ : IsFibrant (r.R.obj Z) := r.r_fibrant Z
  exact ordinaryHom_parameter q r (q.Q.map f) (q.Q.obj Y) (r.R.obj Z) g

/-- The complete represented derived Hom function is natural in every original second-variable
arrow. -/
theorem representedHomEquiv_source (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X : C)
    {Y Y' : C} (f : Y ⟶ Y') (Z : C)
    (g : ((tensor q).obj ((π).obj X)).obj ((π).obj Y') ⟶ (π).obj Z) :
    representedHomEquiv q r X Y Z (((tensor q).obj ((π).obj X)).map ((π).map f) ≫ g) =
      (π).map f ≫ representedHomEquiv q r X Y' Z g := by
  have hArg : (comparison q X Y).inv ≫
      (((tensor q).obj ((π).obj X)).map ((π).map f) ≫ g) ≫ (rProjectionIso r).hom.app Z =
      (π).map (q.Q.obj X ◁ q.Q.map f) ≫
        ((comparison q X Y').inv ≫ g ≫ (rProjectionIso r).hom.app Z) := by
    simp only [Category.assoc]
    rw [reassoc_of% (comparison_inv_naturality_right q X f).symm]
  have hQ : (qProjectionIso q).inv.app Y ≫ (π).map (q.Q.map f) =
      (π).map f ≫ (qProjectionIso q).inv.app Y' :=
    ((qProjectionIso q).inv.naturality f).symm
  rw [representedHomEquiv_apply, representedHomEquiv_apply, hArg, originalHomEquiv_source]
  simp only [Category.assoc]
  rw [reassoc_of% hQ]

/-- The complete represented derived Hom function is natural in every original target arrow. -/
theorem representedHomEquiv_target (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X Y : C)
    {Z Z' : C} (f : Z ⟶ Z') (g : ((tensor q).obj ((π).obj X)).obj ((π).obj Y) ⟶ (π).obj Z) :
    representedHomEquiv q r X Y Z' (g ≫ (π).map f) =
      representedHomEquiv q r X Y Z g ≫ ((derivedInternalHom q r).obj (op ((π).obj X))).map
        ((π).map f) := by
  have hR : (π).map f ≫ (rProjectionIso r).hom.app Z' =
      (rProjectionIso r).hom.app Z ≫ (π).map (r.R.map f) :=
    (rProjectionIso r).hom.naturality f
  have hArg : (comparison q X Y).inv ≫ (g ≫ (π).map f) ≫ (rProjectionIso r).hom.app Z' =
      ((comparison q X Y).inv ≫ g ≫ (rProjectionIso r).hom.app Z) ≫ (π).map (r.R.map f) := by
    simp only [Category.assoc]
    rw [hR]
  have hHom : (π).map ((ihom (q.Q.obj X)).map (r.R.map f)) ≫ (homComparison q r X Z').inv =
      (homComparison q r X Z).inv ≫
        ((derivedInternalHom q r).obj (op ((π).obj X))).map ((π).map f) :=
    ((homProjectionIso q r).inv.app (op X)).naturality f
  rw [representedHomEquiv_apply, representedHomEquiv_apply, hArg, originalHomEquiv_target]
  simp only [Category.assoc]
  rw [hHom]

/-- The full represented derived Hom function is natural in every original tensor-parameter arrow.
-/
theorem representedHomEquiv_parameter (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C))
    {X X' : C} (f : X ⟶ X') (Y Z : C)
    (g : ((tensor q).obj ((π).obj X')).obj ((π).obj Y) ⟶ (π).obj Z) :
    representedHomEquiv q r X Y Z (((tensor q).map ((π).map f)).app ((π).obj Y) ≫ g) =
      representedHomEquiv q r X' Y Z g ≫ ((derivedInternalHom q r).map ((π).map f).op).app ((π).obj
        Z) := by
  have hArg : (comparison q X Y).inv ≫
      (((tensor q).map ((π).map f)).app ((π).obj Y) ≫ g) ≫ (rProjectionIso r).hom.app Z =
      (π).map (q.Q.map f ▷ q.Q.obj Y) ≫
        ((comparison q X' Y).inv ≫ g ≫ (rProjectionIso r).hom.app Z) := by
    simp only [Category.assoc]
    rw [reassoc_of% (comparison_inv_naturality_left q f Y).symm]
  have hHom : (π).map ((MonoidalClosed.pre (q.Q.map f)).app (r.R.obj Z)) ≫ (homComparison q r X
    Z).inv =
      (homComparison q r X' Z).inv ≫
        ((derivedInternalHom q r).map ((π).map f).op).app ((π).obj Z) :=
    congrArg (fun t => t.app Z) ((homProjectionIso q r).inv.naturality f.op)
  rw [representedHomEquiv_apply, representedHomEquiv_apply, hArg, originalHomEquiv_parameter]
  simp only [Category.assoc]
  rw [hHom]

end HomotopicalAlgebra.DerivedTensorSourceAdjunctionSource
