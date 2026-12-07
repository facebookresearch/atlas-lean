/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMAugmentationSectionLift

/-!
# When the chosen Eilenberg–Moore bar contraction lifts

If the action is invertible, the carrier unit at the algebra and at every positive
iterate is invertible. Thus the chosen carrier extra degeneracy is inverse to the
outer face in each degree. Reflecting isomorphisms through the algebra forgetful
functor identifies its literal lift with the inverse of the actual algebra face.
-/

public noncomputable section

open CategoryTheory Opposite
open SimplicialObject.Augmented

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C}

private theorem unit_next_iso (X : C) [IsIso (T.η.app X)] : IsIso (T.η.app (T.obj X)) := by
  have h : T.η.app (T.obj X) = T.map (T.η.app X) :=
    (cancel_epi (T.η.app X)).mp (T.η.naturality (T.η.app X))
  rw [h]
  infer_instance

private theorem unit_pow_iso (n : ℕ) (X : C) [IsIso (T.η.app X)] :
    IsIso (T.η.app ((monadPow T n).obj X)) := by
  induction n generalizing X with
  | zero => exact inferInstanceAs (IsIso (T.η.app X))
  | succ n ih =>
    let := unit_next_iso (T := T) X
    exact ih (T.obj X)

private theorem unit_iso (A : T.Algebra) [IsIso A.a] : IsIso (T.η.app A.A) := by
  have h : T.η.app A.A = inv A.a :=
    (cancel_mono A.a).mp (A.unit.trans (IsIso.inv_hom_id A.a).symm)
  rw [h]
  infer_instance

private theorem emExtra_s_iso (A : T.Algebra) [IsIso A.a] (n : ℕ) :
    IsIso ((emExtra A).s n) := by
  let := unit_iso A
  have hu : IsIso ((resolutionExtra A).s n) := by
    rw [resolutionExtra_s, BarRegularContraction.s_app]
    let := unit_pow_iso (T := T) n A.A
    exact IsIso.comp_isIso' (unit_next_iso (T := T) ((monadPow T n).obj A.A))
      (eqToIso (BarRegularContraction.barObj_obj_succ_eq
        (algebraLeftModule A) n ⟨PUnit.unit⟩).symm).isIso_hom
  let := hu
  unfold emExtra
  change IsIso ((drop.mapIso (emLiteralIso A).symm).inv.app (op (SimplexCategory.mk n)) ≫
    (resolutionExtra A).s n ≫
      (drop.mapIso (emLiteralIso A).symm).hom.app (op (SimplexCategory.mk (n + 1))))
  infer_instance

private def liftInverse {X Y : T.Algebra} (f : Y ⟶ X) (s : X.A ⟶ Y.A) [sIso : IsIso s]
    (hs : s ≫ T.forget.map f = 𝟙 X.A) : {g : X ⟶ Y // T.forget.map g = s} := by
  have h : T.forget.map f = inv s :=
    (cancel_epi s).mp (hs.trans (IsIso.hom_inv_id s).symm)
  letI : IsIso (T.forget.map f) := h.symm ▸ inferInstanceAs (IsIso (inv s))
  letI : IsIso f := isIso_of_reflects_iso f T.forget
  refine ⟨inv f, (cancel_mono (T.forget.map f)).mp ?_⟩
  exact ((T.forget.map_comp (inv f) f).symm.trans
    ((congrArg T.forget.map (IsIso.inv_hom_id f)).trans (T.forget.map_id X))).trans hs.symm

private abbrev faceZero (A : T.Algebra) (n : ℕ) :=
  (emEvaluatedAugmented A).left.δ (0 : Fin (n + 2))

private theorem forget_face (A : T.Algebra) (n : ℕ) (i : Fin (n + 2)) :
    T.forget.map ((emEvaluatedAugmented A).left.δ i) = (emLiteralAugmented A).left.δ i :=
  (whiskeringObj_obj_left_δ T.forget (emEvaluatedAugmented A) i).symm

private theorem forget_degeneracy (A : T.Algebra) (n : ℕ) (i : Fin (n + 1)) :
    T.forget.map ((emEvaluatedAugmented A).left.σ i) = (emLiteralAugmented A).left.σ i :=
  (whiskeringObj_obj_left_σ T.forget (emEvaluatedAugmented A) i).symm

private theorem forget_aug (A : T.Algebra) : T.forget.map (emAugmentationAtZero A) =
    (emLiteralAugmented A).hom.app (op (SimplexCategory.mk 0)) :=
  (whiskeringObj_obj_hom_app_mk T.forget (emEvaluatedAugmented A) 0).symm

private def liftedSection (A : T.Algebra) [IsIso A.a] :
    {g : A ⟶ (emEvaluatedAugmented A).left.obj (op (SimplexCategory.mk 0)) //
      T.forget.map g = (emExtra A).s'} :=
  liftInverse (emAugmentationAtZero A) (emExtra A).s' (sIso := (emExtra_s' A).symm ▸ unit_iso A)
    ((congrArg (fun f ↦ (emExtra A).s' ≫ f) (forget_aug A)).trans (emExtra A).s'_comp_ε)

private def liftedDegeneracy (A : T.Algebra) [IsIso A.a] (n : ℕ) :
    {g : (emEvaluatedAugmented A).left.obj (op (SimplexCategory.mk n)) ⟶
        (emEvaluatedAugmented A).left.obj (op (SimplexCategory.mk (n + 1))) //
      T.forget.map g = (emExtra A).s n} :=
  liftInverse (faceZero A n) ((emExtra A).s n) (sIso := emExtra_s_iso A n)
    ((congrArg (fun f ↦ (emExtra A).s n ≫ f) (forget_face A n 0)).trans
      ((emExtra A).s_comp_δ₀ n))

/-- For an invertible action, the literal extra degeneracy lifts on the original algebra bar.
Its section is inverse to the augmentation and its degree maps are inverse to the outer faces. -/
def emExtraAlgebra (A : T.Algebra) [IsIso A.a] : ExtraDegeneracy (emEvaluatedAugmented A) where
  s' := (liftedSection A).val
  s n := (liftedDegeneracy A n).val
  s'_comp_ε := by
    apply T.forget.map_injective
    exact (congrArg₂ (fun k l ↦ k ≫ l) (liftedSection A).property (forget_aug A)).trans
      ((emExtra A).s'_comp_ε.trans (T.forget.map_id A).symm)
  s₀_comp_δ₁ := by
    apply T.forget.map_injective
    exact (congrArg₂ (fun k l ↦ k ≫ l) (liftedDegeneracy A 0).property (forget_face A 0 1)).trans
      ((emExtra A).s₀_comp_δ₁.trans
        (congrArg₂ (fun k l ↦ k ≫ l) (forget_aug A) (liftedSection A).property).symm)
  s_comp_δ₀ n := by
    apply T.forget.map_injective
    exact (congrArg₂ (fun k l ↦ k ≫ l) (liftedDegeneracy A n).property (forget_face A n 0)).trans
      ((emExtra A).s_comp_δ₀ n |>.trans (T.forget.map_id _).symm)
  s_comp_δ n i := by
    apply T.forget.map_injective
    exact (congrArg₂ (fun k l ↦ k ≫ l) (liftedDegeneracy A (n + 1)).property
      (forget_face A (n + 1) i.succ)).trans ((emExtra A).s_comp_δ n i |>.trans
        (congrArg₂ (fun k l ↦ k ≫ l) (forget_face A n i) (liftedDegeneracy A n).property).symm)
  s_comp_σ n i := by
    apply T.forget.map_injective
    exact (congrArg₂ (fun k l ↦ k ≫ l) (liftedDegeneracy A n).property
      (forget_degeneracy A (n + 1) i.succ)).trans ((emExtra A).s_comp_σ n i |>.trans
        (congrArg₂ (fun k l ↦ k ≫ l) (forget_degeneracy A n i)
          (liftedDegeneracy A (n + 1)).property).symm)

/-- Forgetting the algebra lift gives exactly the chosen carrier extra degeneracy. -/
theorem emExtraAlgebra_map (A : T.Algebra) [IsIso A.a] :
    (emExtraAlgebra A).map T.forget = emExtra A := by
  apply ExtraDegeneracy.ext
  · exact (liftedSection A).property
  · funext n
    exact (liftedDegeneracy A n).property

/-- The chosen carrier extra degeneracy has a unique literal lift precisely when the
algebra action is invertible. -/
theorem emExtra_existsUnique_algebra_iff (A : T.Algebra) :
    (∃! e : ExtraDegeneracy (emEvaluatedAugmented A), e.map T.forget = emExtra A) ↔ IsIso A.a := by
  constructor
  · rintro ⟨e, he, _⟩
    have hs : T.forget.map e.s' = (emExtra A).s' := congrArg ExtraDegeneracy.s' he
    apply (emExtra_existsUnique_lift_iff_isIso A).mp
    exact ⟨e.s', hs, fun s h ↦ T.forget.map_injective (h.trans hs.symm)⟩
  · intro hi
    let := hi
    refine ⟨emExtraAlgebra A, emExtraAlgebra_map A, ?_⟩
    intro e he
    have he' := he.trans (emExtraAlgebra_map A).symm
    apply ExtraDegeneracy.ext
    · apply T.forget.map_injective
      exact congrArg ExtraDegeneracy.s' he'
    · funext n
      apply T.forget.map_injective
      exact congrArg (fun d ↦ d.s n) he'

end CategoryTheory.Monad
