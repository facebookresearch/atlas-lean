/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointCokernelAssembly

/-!
# Original heterogeneous image coefficients act on joint wide quotients

Independent source coefficients and the original common-target coefficient
earn maps of the individual cokernel coforks. The native wide pushout assembles
their actual joint descent. Original projection cancellation supplies its
identity, composition and chosen coproduct-cokernel naturality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]

/-- Actual image squares earn the original joint-cokernel coefficient map. -/
def wideJointCokernelMap (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i)
    (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideJointCokernel f Q ⟶ wideJointCokernel g S :=
  WidePushout.desc (arrows := fun i => (Q i).π) (q ≫ wideJointCokernelπ g S)
    (fun i => CokernelCofork.mapOfIsColimit (hQ i) (S i)
      (Arrow.homMk (p i) q ((w i).symm)) ≫ WidePushout.ι (fun i => (S i).π) i)
    (by
      intro i
      rw [← Category.assoc, CokernelCofork.π_mapOfIsColimit, Category.assoc,
        WidePushout.arrow_ι])

/-- The original common-target coefficient square is retained by the actual joint map. -/
@[reassoc (attr := simp)]
theorem wideJointCokernelπ_map (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i)
    (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideJointCokernelπ f Q ≫ wideJointCokernelMap f Q g S hQ p q w =
      q ≫ wideJointCokernelπ g S := by
  simp only [wideJointCokernelMap, wideJointCokernelπ, WidePushout.head_desc]

/-- The actual component map is the original native cokernel-cofork descent. -/
@[reassoc (attr := simp)]
theorem wideJointCokernel_ι_map (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i)
    (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) (i : I) :
    WidePushout.ι (fun i => (Q i).π) i ≫ wideJointCokernelMap f Q g S hQ p q w =
      CokernelCofork.mapOfIsColimit (hQ i) (S i) (Arrow.homMk (p i) q ((w i).symm)) ≫
        WidePushout.ι (fun i => (S i).π) i := by
  simp only [wideJointCokernelMap, WidePushout.ι_desc]

/-- Original identity squares induce identity on the actual joint wide quotient. -/
theorem wideJointCokernelMap_id (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernelMap f Q f Q hQ (fun i => 𝟙 (Y i)) (𝟙 X)
      (by intro i; simp only [Category.id_comp, Category.comp_id]) = 𝟙 _ := by
  apply wideJointCokernel_hom_ext f Q hQ
  rw [wideJointCokernelπ_map, Category.id_comp, Category.comp_id]

section Composition

variable {X'' : C} {Y'' : I → C} (h : ∀ i, Y'' i ⟶ X'')
  (T : ∀ i, CokernelCofork (h i))
  [HasWidePushout X'' (fun i => (T i).pt) (fun i => (T i).π)]

/-- Original heterogeneous image coefficients retain actual joint-map composition. -/
theorem wideJointCokernelMap_comp (hQ : ∀ i, IsColimit (Q i)) (hS : ∀ i, IsColimit (S i))
    (p : ∀ i, Y i ⟶ Y' i) (p' : ∀ i, Y' i ⟶ Y'' i) (q : X ⟶ X') (q' : X' ⟶ X'')
    (w : ∀ i, f i ≫ q = p i ≫ g i) (w' : ∀ i, g i ≫ q' = p' i ≫ h i) :
    wideJointCokernelMap f Q g S hQ p q w ≫ wideJointCokernelMap g S h T hS p' q' w' =
      wideJointCokernelMap f Q h T hQ (fun i => p i ≫ p' i) (q ≫ q')
        (by intro i; rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) := by
  apply wideJointCokernel_hom_ext f Q hQ
  simp only [Category.assoc, wideJointCokernelπ_map, wideJointCokernelπ_map_assoc]

end Composition

section Coproduct

variable [HasCoproduct Y] [HasCoproduct Y']
  [HasCokernel (Sigma.desc f)] [HasCokernel (Sigma.desc g)]

/-- Original component image squares earn the actual coproduct-desc coefficient square. -/
theorem familyCoproduct_coefficient_square (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) : Sigma.desc f ≫ q = Sigma.map p ≫ Sigma.desc g := by
  apply Sigma.hom_ext
  intro i
  calc
    Sigma.ι Y i ≫ (Sigma.desc f ≫ q) = f i ≫ q := by
      rw [← Category.assoc, Sigma.ι_comp_desc]
    _ = p i ≫ g i := w i
    _ = Sigma.ι Y i ≫ (Sigma.map p ≫ Sigma.desc g) := by
      rw [← Category.assoc, Sigma.ι_map, Category.assoc, Sigma.ι_comp_desc]

/-- The earned coproduct-cokernel chart retains original joint coefficient naturality. -/
theorem wideJointCokernelCoproductIso_naturality (hQ : ∀ i, IsColimit (Q i))
    (hS : ∀ i, IsColimit (S i)) (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideJointCokernelMap f Q g S hQ p q w ≫ (wideJointCokernelCoproductIso g S hS).hom =
      (wideJointCokernelCoproductIso f Q hQ).hom ≫
        cokernel.map (Sigma.desc f) (Sigma.desc g) (Sigma.map p) q
          (familyCoproduct_coefficient_square f g p q w) := by
  letI := wideJointCokernelπ_epi f Q hQ
  apply (cancel_epi (wideJointCokernelπ f Q)).mp
  simp only [Category.assoc, wideJointCokernelπ_map, wideJointCokernelπ_map_assoc,
    wideJointCokernelπ_coproductIso_hom, cokernel.map, cokernel.π_desc,
    wideJointCokernelπ_coproductIso_hom_assoc]

end Coproduct

end CategoryTheory.Limits.JointEquations

