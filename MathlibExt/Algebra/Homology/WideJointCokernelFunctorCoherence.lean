/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointCokernelLocalFunctorTransport
public import MathlibExt.Algebra.Homology.WideJointCokernelCoefficientMaps

/-!
# Original finite quotient comparisons retain coefficient and functor naturality

Actual heterogeneous image coefficients commute with the native family-cokernel
comparison. A natural transformation of zero-preserving functors gives its
original mixed square. Projection cancellation proves both laws with the
original quotient directions and independent category worlds retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => F.obj (Y' i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (Sigma.desc (fun i => F.map (g i)))]

/-- Original independent image coefficients commute with the actual family-cokernel comparison. -/
theorem wideJointCokernelComparison_naturality (hQ : ∀ i, IsColimit (Q i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideJointCokernelComparison F f Q ≫ F.map (wideJointCokernelMap f Q g S hQ p q w) =
      cokernel.map (Sigma.desc (fun i => F.map (f i))) (Sigma.desc (fun i => F.map (g i)))
        (Sigma.map (fun i => F.map (p i))) (F.map q)
        (familyCoproduct_coefficient_square _ _ _ _
          (by intro i; rw [← F.map_comp, ← F.map_comp, w i])) ≫
            wideJointCokernelComparison F g S := by
  apply (cancel_epi (cokernel.π (Sigma.desc (fun i => F.map (f i))))).mp
  simp only [Category.assoc, wideJointCokernelπ_comparison,
    wideJointCokernelπ_comparison_assoc, cokernel.map, cokernel.π_desc]
  rw [← F.map_comp, wideJointCokernelπ_map, F.map_comp]

section Transformation

variable (G : C ⥤ D) [Functor.PreservesZeroMorphisms G]
  [HasCoproduct (fun i => G.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => G.map (f i)))]

/-- Actual natural coefficients retain the original mixed family-quotient square. -/
theorem wideJointCokernelComparison_transformation (a : F ⟶ G) :
    wideJointCokernelComparison F f Q ≫ a.app (wideJointCokernel f Q) =
      cokernel.map (Sigma.desc (fun i => F.map (f i))) (Sigma.desc (fun i => G.map (f i)))
        (Sigma.map (fun i => a.app (Y i))) (a.app X)
        (familyCoproduct_coefficient_square _ _ _ _ (fun i => a.naturality (f i))) ≫
          wideJointCokernelComparison G f Q := by
  apply (cancel_epi (cokernel.π (Sigma.desc (fun i => F.map (f i))))).mp
  simp only [Category.assoc, wideJointCokernelπ_comparison,
    wideJointCokernelπ_comparison_assoc, cokernel.map, cokernel.π_desc]
  exact a.naturality (wideJointCokernelπ f Q)

end Transformation

section Identity

variable [HasCoproduct Y] [HasCokernel (Sigma.desc f)]

/-- Identity-functor transport is the inverse original coproduct-cokernel chart. -/
theorem wideJointCokernelComparison_id (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernelComparison (𝟭 C) f Q = (wideJointCokernelCoproductIso f Q hQ).inv := by
  apply (cancel_epi (cokernel.π (Sigma.desc f))).mp
  simp only [wideJointCokernelπ_comparison, wideJointCokernelπ_coproductIso_inv, Functor.id_map]

end Identity

end CategoryTheory.Limits.JointEquations

