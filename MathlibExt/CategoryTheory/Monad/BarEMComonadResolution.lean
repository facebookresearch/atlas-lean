/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore
public import MathlibExt.CategoryTheory.Monad.AdjunctionBarResolution
public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import MathlibExt.AlgebraicTopology.SimplicialObject.HomOfComponents

/-!
# The evaluated Eilenberg–Moore bar as a comonad resolution

Both constructions count public indices from the outer end. Thus the evaluated bar
agrees with the native resolution of the free–forgetful comonad without an additional
simplicial reversal.
-/

public noncomputable section

open CategoryTheory Opposite Comonad

namespace CategoryTheory.Monad

universe v u
variable {C : Type u} [Category.{v} C] {T : Monad C}

private abbrev G (T : Monad C) := T.adj.toComonad
private abbrev point : Discrete PUnit.{1} := ⟨PUnit.unit⟩

private theorem counit_carrier (A : T.Algebra) : ((G T).ε.app A).f = A.a := by
  change T.toFunctor.map (𝟙 A.A) ≫ A.a = A.a
  rw [Functor.map_id, Category.id_comp]

private theorem comult_carrier (A : T.Algebra) :
    ((G T).δ.app A).f = T.map (T.η.app A.A) := by
  change T.map (T.η.app A.A ≫ 𝟙 _) = _
  rw [Category.comp_id]

private def powerIso : (n : ℕ) → (A : T.Algebra) →
    T.free.obj ((monadPow T n).obj A.A) ≅ (comonadPow (G T) (n + 1)).obj A
  | 0, A => Iso.refl (T.free.obj A.A)
  | n + 1, A => powerIso n (T.free.obj A.A)

private theorem powerIso_natural (n : ℕ) {A B : T.Algebra} (f : A ⟶ B) :
    (powerIso n A).hom ≫ (comonadPow (G T) (n + 1)).map f =
      T.free.map ((monadPow T n).map f.f) ≫ (powerIso n B).hom := by
  induction n generalizing A B with
  | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ n ih => exact ih (T.free.map f.f)

private theorem compare_first (n : ℕ) (A : T.Algebra) :
    (powerIso (n + 1) A).hom ≫ epsilonAtPos (G T) (n + 1) (Fin.last (n + 1)) A =
      rightActionPow T emRightModule n A.A ≫ (powerIso n A).hom := by
  induction n generalizing A with
  | zero =>
    change (𝟙 _) ≫ (G T).ε.app (T.free.obj A.A) = emAction.app A.A ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact Algebra.Hom.ext (counit_carrier (T.free.obj A.A))
  | succ n ih => exact ih (T.free.obj A.A)

private theorem compare_last (n : ℕ) (A : T.Algebra) :
    (powerIso (n + 1) A).hom ≫ epsilonAtPos (G T) (n + 1) 0 A =
      T.free.map ((monadPow T n).map A.a) ≫ (powerIso n A).hom := by
  have h := powerIso_natural n ((G T).ε.app A)
  exact h.trans (congrArg (fun f : (T.obj A.A) ⟶ A.A ↦
    T.free.map ((monadPow T n).map f) ≫ (powerIso n A).hom) (counit_carrier A))

private theorem compare_middle (n : ℕ) (i : Fin n) (A : T.Algebra) :
    (powerIso (n + 1) A).hom ≫ epsilonAtPos (G T) (n + 1) i.succ.castSucc A =
      T.free.map (muAtPos T n i A.A) ≫ (powerIso n A).hom := by
  induction n generalizing A with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact (compare_last n (T.free.obj A.A))
    | succ i => exact ih i (T.free.obj A.A)

private theorem compare_sigma (n : ℕ) (i : Fin (n + 1)) (A : T.Algebra) :
    (powerIso n A).hom ≫ deltaAtPos (G T) (n + 1) i A =
      T.free.map (etaAtPos T n i A.A) ≫ (powerIso (n + 1) A).hom := by
  induction n generalizing A with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; simp)
    subst i
    change (𝟙 _) ≫ (G T).δ.app A = T.free.map (T.η.app A.A) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact Algebra.Hom.ext (comult_carrier A)
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h := powerIso_natural n ((G T).δ.app A)
      exact h.trans (congrArg (fun f : T.obj A.A ⟶ T.obj (T.obj A.A) ↦
        T.free.map ((monadPow T n).map f) ≫ (powerIso n (T.free.obj (T.obj A.A))).hom)
        (comult_carrier A))
    | succ i => exact ih i (T.free.obj A.A)

private abbrev resolution (A : T.Algebra) := Comonad.resolutionAugmented (G T) A

private def levelIso (A : T.Algebra) (n : ℕ) :
    (emEvaluatedAugmented A).left.obj (op (SimplexCategory.mk n)) ≅
      (resolution A).left.obj (op (SimplexCategory.mk n)) :=
  powerIso n A

private theorem level_face (A : T.Algebra) {n : ℕ} (i : Fin (n + 2)) :
    (levelIso A (n + 1)).hom ≫ (resolution A).left.δ i =
      (emEvaluatedAugmented A).left.δ i ≫ (levelIso A n).hom := by
  have hd : (resolution A).left.δ i = epsilonAtPos (G T) (n + 1) i.rev A :=
    Comonad.resolutionBar_map_δ_op _ _ i
  have he : (emEvaluatedAugmented A).left.δ i =
      barFaceApp (T := T) (R := emRightModule) (L := algebraLeftModule A) n i point := by
    change emEvalAlgebra.map ((emBar A).map (SimplexCategory.δ i).op) = _
    rw [emBar_map_δ_op]
    rfl
  change (powerIso (n + 1) A).hom ≫ (resolution A).left.δ i =
      (emEvaluatedAugmented A).left.δ i ≫ (powerIso n A).hom
  rw [hd, he]
  cases i using Fin.cases with
  | zero =>
    rw [barFaceApp_of_val_zero rfl]
    exact compare_first n A
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [barFaceApp_of_val_last rfl, algebraLeftModule_action_app]
      have hi : (Fin.last (n + 1)).rev = 0 := Fin.ext (by simp)
      exact hi.symm ▸ compare_last n A
    | cast i =>
      rw [barFaceApp_of_middle (k := i) rfl, barMuAtPos_rev]
      have hi : i.castSucc.succ.rev = i.rev.succ.castSucc := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        have := i.isLt
        omega
      exact hi.symm ▸ compare_middle n i.rev A

private theorem level_degeneracy (A : T.Algebra) {n : ℕ} (i : Fin (n + 1)) :
    (levelIso A n).hom ≫ (resolution A).left.σ i =
      (emEvaluatedAugmented A).left.σ i ≫ (levelIso A (n + 1)).hom := by
  have hd : (resolution A).left.σ i = deltaAtPos (G T) (n + 1) i.rev A :=
    Comonad.resolutionBar_map_σ_op _ _ i
  have he : (emEvaluatedAugmented A).left.σ i = T.free.map (barEtaAtPos T n i A.A) := by
    change emEvalAlgebra.map ((emBar A).map (SimplexCategory.σ i).op) = _
    rw [emBar_map_σ_op]
    rfl
  change (powerIso n A).hom ≫ (resolution A).left.σ i =
    (emEvaluatedAugmented A).left.σ i ≫ (powerIso (n + 1) A).hom
  rw [hd, he]
  exact compare_sigma n i.rev A

private def simplicialIso (A : T.Algebra) : (emEvaluatedAugmented A).left ≅ (resolution A).left :=
  NatIso.ofComponents (fun q ↦ levelIso A q.unop.len)
    (fun f ↦ (SimplicialObject.homOfComponents (fun n ↦ (levelIso A n).hom)
      (level_face A) (level_degeneracy A)).naturality f)

/-- The original augmented evaluated bar is the native comonad resolution of the algebra,
with the same augmentation target and the same numbering of faces and degeneracies. -/
def emEvaluatedAugmentedComonadResolutionIso (A : T.Algebra) :
    emEvaluatedAugmented A ≅ Comonad.resolutionAugmented T.adj.toComonad A := by
  refine Comma.isoMk (simplicialIso A) (Iso.refl A) ?_
  apply SimplicialObject.toConst_ext_zero
  change (levelIso A 0).hom ≫ (resolution A).hom.app (op (SimplexCategory.mk 0)) =
    (emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk 0)) ≫ 𝟙 A
  have hc : (resolution A).hom.app (op (SimplexCategory.mk 0)) = (G T).ε.app A :=
    Comonad.resolutionAugmented_hom_zero _ _
  have he : (emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk 0)) = (G T).ε.app A := by
    apply Algebra.Hom.ext
    exact ((SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk T.forget
      (emEvaluatedAugmented A) 0).symm.trans (emLiteralAugmented_hom_zero A)).trans
        (counit_carrier A).symm
  rw [hc, he]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end CategoryTheory.Monad
