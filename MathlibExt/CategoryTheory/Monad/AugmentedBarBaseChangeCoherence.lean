/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.CrossPowerTransport
public import MathlibExt.CategoryTheory.Monad.EilenbergMooreBaseChange
public import MathlibExt.CategoryTheory.Monad.AdjunctionBarResolution
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.CategoryTheory.CommSq

/-!
# Cross-category base change for augmented monad bar resolutions

For a strong comparison of monads along `F : C ⥤ D`, all components of the native
augmented bar resolution of a `T`-algebra can be mapped along `F`. The resulting
augmented simplicial object is compared with the native resolution of the transported
`S`-algebra using the iterated comparison of monad powers.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad.StrongEMBaseChange

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {T : Monad C} {S : Monad D} {F : C ⥤ D} (M : StrongEMBaseChange T S F)

private abbrev cross (n : ℕ) (X : C) :=
  crossMonadPowerIso T S F M.comparisonIso.symm n X

private theorem cross_hom_succ (n : ℕ) (X : C) :
    (M.cross (n + 1) X).hom = (M.cross n (T.obj X)).hom ≫
      (monadPow S n).map ((M.comparisonIso.app X).inv) := rfl

private theorem inv_unit (X : C) :
    F.map (T.η.app X) ≫ (M.comparisonIso.app X).inv = S.η.app (F.obj X) := by
  rw [Iso.comp_inv_eq]
  exact (M.unit_app X).symm

private theorem inv_mul (X : C) :
    F.map (T.μ.app X) ≫ (M.comparisonIso.app X).inv =
      (M.comparisonIso.app (T.obj X)).inv ≫
        S.map (M.comparisonIso.app X).inv ≫ S.μ.app (F.obj X) := by
  rw [Iso.comp_inv_eq]
  have h : S.μ.app (F.obj X) ≫ (M.comparisonIso.app X).hom =
      S.map (M.comparisonIso.app X).hom ≫ (M.comparisonIso.app (T.obj X)).hom ≫
        F.map (T.μ.app X) := M.multiplication_app X
  rw [Category.assoc, Category.assoc, h, ← S.map_comp_assoc, Iso.inv_hom_id, S.map_id,
    Category.id_comp, Iso.inv_hom_id_assoc]

private theorem cross_mu (n : ℕ) (i : Fin n) (X : C) :
    CommSq (F.map (muAtPos T n i X)) (M.cross (n + 1) X).hom
      (M.cross n X).hom (muAtPos S n i (F.obj X)) := by
  constructor
  induction n generalizing X with
  | zero => exact isEmptyElim i
  | succ n ih =>
    rcases i with ⟨_ | k, hk⟩
    · rw [muAtPos_zero_eq, muAtPos_zero_eq, M.cross_hom_succ n, ← Category.assoc]
      rw [crossMonadPowerIso_naturality T S F M.comparisonIso.symm n (T.μ.app X)]
      rw [Category.assoc, ← (monadPow S n).map_comp, M.inv_mul,
        (monadPow S n).map_comp, (monadPow S n).map_comp, ← Category.assoc, ← Category.assoc]
      rfl
    · let j : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      rw [muAtPos_succ_eq _ j, muAtPos_succ_eq _ j, M.cross_hom_succ (n + 1) X,
        M.cross_hom_succ n X, ← Category.assoc, ih j (T.obj X), Category.assoc]
      rw [Category.assoc]
      exact congrArg ((M.cross (n + 1) (T.obj X)).hom ≫ ·)
        (muAtPos_naturality S n j ((M.comparisonIso.app X).inv)).symm

private theorem cross_action (A : T.Algebra) (n : ℕ) :
    CommSq (F.map ((monadPow T n).map A.a)) (M.cross (n + 1) A.A).hom
      (M.cross n A.A).hom ((monadPow S n).map ((M.lift.obj A).a)) := by
  constructor
  change F.map ((monadPow T n).map A.a) ≫ (M.cross n A.A).hom =
    (M.cross (n + 1) A.A).hom ≫
      (monadPow S n).map ((M.comparisonIso.app A.A).hom ≫ F.map A.a)
  rw [crossMonadPowerIso_naturality T S F M.comparisonIso.symm n A.a, M.cross_hom_succ,
    Category.assoc, ← (monadPow S n).map_comp, Iso.inv_hom_id_assoc]

private abbrev successorIso (T : Monad C) (n : ℕ) (X : C) :
    (monadPow T (n + 1)).obj X ≅ T.obj ((monadPow T n).obj X) :=
  eqToIso (monadPow_succ_obj_eq T n X)

private theorem regularFace (A : T.Algebra) (n : ℕ) (i : Fin (n + 1)) :
    CommSq (muAtPos T (n + 1) i.rev A.A) (successorIso T (n + 1) A.A).hom
      (successorIso T n A.A).hom
      ((resolutionBar A).map (SimplexCategory.δ i.castSucc).op) := by
  constructor
  rw [resolutionBar_map_δ_op]
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [Fin.rev_zero, barFaceApp_of_val_zero (by rfl), rightActionPow_eq]
    exact BarRegularContraction.mu_last_coherence n A.A
  · rw [barFaceApp_of_middle (k := k) (by rfl), Fin.rev_succ]
    exact BarRegularContraction.mu_castSucc_coherence n k.rev A.A

private theorem algebraFace (A : T.Algebra) (n : ℕ) :
    CommSq ((monadPow T (n + 1)).map A.a) (successorIso T (n + 1) A.A).hom
      (successorIso T n A.A).hom
      ((resolutionBar A).map (SimplexCategory.δ (Fin.last (n + 1))).op) := by
  constructor
  rw [resolutionBar_map_δ_op, barFaceApp_of_val_last (by rfl)]
  exact monadPow_succ_obj_eq_naturality T n A.a

private theorem nativeDegeneracy (A : T.Algebra) (n : ℕ) (i : Fin (n + 1)) :
    CommSq (etaAtPos T (n + 1) i.rev.castSucc A.A) (successorIso T n A.A).hom
      (successorIso T (n + 1) A.A).hom ((resolutionBar A).map (SimplexCategory.σ i).op) := by
  constructor
  rw [resolutionBar_map_σ_op]
  exact BarRegularContraction.eta_castSucc_comm_coherence n i.rev A.A

/-- In degree `n`, the comparison is the `n + 1`-fold power comparison, bracketed by the
canonical identifications of the regular bar terms with those powers. -/
def resolutionDegreeIso (A : T.Algebra) (n : ℕ) :
    F.obj ((resolutionBar A).obj (op (SimplexCategory.mk n))) ≅
      (resolutionBar (M.lift.obj A)).obj (op (SimplexCategory.mk n)) :=
  (F.mapIso (eqToIso (monadPow_succ_obj_eq T n A.A)).symm ≪≫
    crossMonadPowerIso T S F M.comparisonIso.symm (n + 1) A.A) ≪≫
    eqToIso (monadPow_succ_obj_eq S n (F.obj A.A))

private theorem degree_regularFace (A : T.Algebra) (n : ℕ) (i : Fin (n + 1)) :
    F.map ((resolutionBar A).map (SimplexCategory.δ i.castSucc).op) ≫
        (M.resolutionDegreeIso A n).hom =
      (M.resolutionDegreeIso A (n + 1)).hom ≫
        (resolutionBar (M.lift.obj A)).map (SimplexCategory.δ i.castSucc).op := by
  have left := CommSq.vert_inv (g := F.mapIso (successorIso T (n + 1) A.A))
    (h := F.mapIso (successorIso T n A.A)) ((regularFace A n i).map F)
  exact ((left.vert_comp (M.cross_mu (n + 1) i.rev A.A)).vert_comp
    (regularFace (M.lift.obj A) n i)).w

private theorem degree_algebraFace (A : T.Algebra) (n : ℕ) :
    F.map ((resolutionBar A).map (SimplexCategory.δ (Fin.last (n + 1))).op) ≫
        (M.resolutionDegreeIso A n).hom =
      (M.resolutionDegreeIso A (n + 1)).hom ≫
        (resolutionBar (M.lift.obj A)).map (SimplexCategory.δ (Fin.last (n + 1))).op := by
  have left := CommSq.vert_inv (g := F.mapIso (successorIso T (n + 1) A.A))
    (h := F.mapIso (successorIso T n A.A)) ((algebraFace A n).map F)
  exact ((left.vert_comp (M.cross_action A (n + 1))).vert_comp
    (algebraFace (M.lift.obj A) n)).w

/-- The degree comparison commutes with the native faces: index zero is outer multiplication,
interior indices are counted from the outer end, and the last index is the algebra action. -/
theorem resolutionDegreeIso_face (A : T.Algebra) (n : ℕ) (i : Fin (n + 2)) :
    F.map ((resolutionBar A).map (SimplexCategory.δ i).op) ≫
        (M.resolutionDegreeIso A n).hom =
      (M.resolutionDegreeIso A (n + 1)).hom ≫
        (resolutionBar (M.lift.obj A)).map (SimplexCategory.δ i).op := by
  refine Fin.lastCases (M.degree_algebraFace A n) (M.degree_regularFace A n) i

/-- The degree comparison commutes with all native degeneracies. A right-indexed `σᵢ`
inserts the unit at raw position `i.rev.castSucc`, inside the outer regular factor. -/
theorem resolutionDegreeIso_degeneracy (A : T.Algebra) (n : ℕ) (i : Fin (n + 1)) :
    F.map ((resolutionBar A).map (SimplexCategory.σ i).op) ≫
        (M.resolutionDegreeIso A (n + 1)).hom =
      (M.resolutionDegreeIso A n).hom ≫
        (resolutionBar (M.lift.obj A)).map (SimplexCategory.σ i).op := by
  have left := CommSq.vert_inv (g := F.mapIso (successorIso T n A.A))
    (h := F.mapIso (successorIso T (n + 1) A.A)) ((nativeDegeneracy A n i).map F)
  have middle := crossMonadPowerIso_etaAtPos T S F M.comparisonIso.symm M.inv_unit
    (n + 1) i.rev.castSucc A.A
  exact ((left.vert_comp (CommSq.mk middle)).vert_comp (nativeDegeneracy (M.lift.obj A) n i)).w

/-- The degree comparison at an arbitrary simplex, using its length. -/
def resolutionDegreeIsoAt (A : T.Algebra) (Δ : SimplexCategoryᵒᵖ) :
    F.obj ((resolutionBar A).obj Δ) ≅ (resolutionBar (M.lift.obj A)).obj Δ := by
  obtain ⟨⟨n⟩⟩ := Δ
  exact M.resolutionDegreeIso A n

/-- Postcomposition by the base functor preserves the simplicial bar of the algebra, with the
comparison of each degree induced by the corresponding monad power. -/
def resolutionBarIso (A : T.Algebra) :
    resolutionBar A ⋙ F ≅ resolutionBar (M.lift.obj A) :=
  NatIso.ofComponents (M.resolutionDegreeIsoAt A) (by
    intro Δ Θ f
    let W := (MorphismProperty.naturalityProperty (F₁ := resolutionBar A ⋙ F)
      (F₂ := resolutionBar (M.lift.obj A)) (fun Δ ↦ (M.resolutionDegreeIsoAt A Δ).hom)).unop
    have hδ : ∀ {n : ℕ} (i : Fin (n + 2)), W (SimplexCategory.δ i) :=
      fun {n} i ↦ M.resolutionDegreeIso_face A n i
    have hσ : ∀ {n : ℕ} (i : Fin (n + 1)), W (SimplexCategory.σ i) :=
      fun {n} i ↦ M.resolutionDegreeIso_degeneracy A n i
    have all := SimplexCategory.morphismProperty_eq_top W hδ hσ
    have hf : W f.unop := by rw [all]; trivial
    exact hf)

/-- The simplicial comparison in degree `n` is the canonical degree isomorphism. -/
@[simp]
theorem resolutionBarIso_hom_app_mk (A : T.Algebra) (n : ℕ) :
    (M.resolutionBarIso A).hom.app (op (SimplexCategory.mk n)) =
      (M.resolutionDegreeIso A n).hom := rfl

/-- In degree zero, the isomorphism on the bar terms is the inverse of the original monad
comparison at the algebra carrier. -/
theorem resolutionDegreeIso_zero_hom (A : T.Algebra) :
    (M.resolutionDegreeIso A 0).hom = (M.comparisonIso.app A.A).inv := by
  change (F.map (𝟙 (T.obj A.A)) ≫
    (𝟙 (F.obj (T.obj A.A)) ≫ (M.comparisonIso.app A.A).inv)) ≫
    𝟙 (S.obj (F.obj A.A)) = (M.comparisonIso.app A.A).inv
  simp only [Functor.map_id, Category.id_comp]
  exact Category.comp_id ((M.comparisonIso.app A.A).inv)

/-- After applying `F`, the native augmented resolution of `A` is isomorphic to the native
augmented resolution of the transported algebra. The map on the augmentation target is the
identity of `F.obj A.A`. -/
def resolutionAugmentedIso (A : T.Algebra) :
    (SimplicialObject.Augmented.whiskeringObj C D F).obj (resolutionAugmented A) ≅
      resolutionAugmented (M.lift.obj A) := by
  refine Comma.isoMk (M.resolutionBarIso A) (Iso.refl (F.obj A.A)) ?_
  apply SimplicialObject.toConst_ext_zero
  change (M.resolutionBarIso A).hom.app (op (SimplexCategory.mk 0)) ≫
      (resolutionAugmented (M.lift.obj A)).hom.app (op (SimplexCategory.mk 0)) =
    ((SimplicialObject.Augmented.whiskeringObj C D F).obj (resolutionAugmented A)).hom.app
      (op (SimplexCategory.mk 0)) ≫ 𝟙 (F.obj A.A)
  rw [resolutionBarIso_hom_app_mk, resolutionDegreeIso_zero_hom,
    SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk,
    resolutionAugmented_hom_zero, resolutionAugmented_hom_zero]
  change (M.comparisonIso.app A.A).inv ≫ (M.comparisonIso.app A.A).hom ≫ F.map A.a =
    F.map A.a ≫ 𝟙 (F.obj A.A)
  exact (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm

/-- The forward map of the augmented comparison has the native degree comparison as its
simplicial component. -/
@[simp]
theorem resolutionAugmentedIso_hom_left_app_mk (A : T.Algebra) (n : ℕ) :
    (M.resolutionAugmentedIso A).hom.left.app (op (SimplexCategory.mk n)) =
      (M.resolutionDegreeIso A n).hom := rfl

/-- The backward map of the augmented comparison has the inverse degree comparison as its
simplicial component. -/
@[simp]
theorem resolutionAugmentedIso_inv_left_app_mk (A : T.Algebra) (n : ℕ) :
    (M.resolutionAugmentedIso A).inv.left.app (op (SimplexCategory.mk n)) =
      (M.resolutionDegreeIso A n).inv := rfl

/-- The augmented comparison is the identity on the augmentation target. -/
@[simp]
theorem resolutionAugmentedIso_hom_right (A : T.Algebra) :
    (M.resolutionAugmentedIso A).hom.right = 𝟙 (F.obj A.A) := rfl

private theorem nativeMap {A B : T.Algebra} (f : A ⟶ B) (n : ℕ) :
    CommSq ((monadPow T (n + 1)).map f.f) (successorIso T n A.A).hom
      (successorIso T n B.A).hom ((resolutionHom f).left.app (op (SimplexCategory.mk n))) := by
  constructor
  rw [resolutionHom_left]
  change _ = _ ≫ ((twoSidedBarHom (𝟙 (RightModule.regular T)) (algebraLeftModuleHom f)).app
    (op (SimplexCategory.mk n))).app ⟨PUnit.unit⟩
  rw [twoSidedBarHom_app_app_op_mk, algebraLeftModuleHom_f_app]
  change _ = _ ≫ T.map ((monadPow T n).map f.f) ≫ 𝟙 _
  rw [Category.comp_id]
  exact monadPow_succ_obj_eq_naturality T n f.f

/-- The cross-category augmented bar comparison is natural in algebra morphisms, for the
native augmented resolution functors on both sides. -/
def resolutionAugmentedNatIso :
    resolutionAugmentedFunctor (T := T) ⋙ SimplicialObject.Augmented.whiskeringObj C D F ≅
      M.lift ⋙ resolutionAugmentedFunctor (T := S) :=
  NatIso.ofComponents M.resolutionAugmentedIso (by
    intro A B f
    refine SimplicialObject.Augmented.hom_ext _ _ ?_ ?_
    · apply NatTrans.ext
      funext Δ
      obtain ⟨⟨n⟩⟩ := Δ
      change F.map ((resolutionHom f).left.app (op (SimplexCategory.mk n))) ≫
          (M.resolutionDegreeIso B n).hom =
        (M.resolutionDegreeIso A n).hom ≫
          (resolutionHom (M.lift.map f)).left.app (op (SimplexCategory.mk n))
      have left := CommSq.vert_inv (g := F.mapIso (successorIso T n A.A))
        (h := F.mapIso (successorIso T n B.A)) ((nativeMap f n).map F)
      have middle := crossMonadPowerIso_naturality T S F M.comparisonIso.symm (n + 1) f.f
      exact ((left.vert_comp (CommSq.mk middle)).vert_comp (nativeMap (M.lift.map f) n)).w
    · rw [Comma.comp_right, Comma.comp_right, resolutionAugmentedIso_hom_right,
        resolutionAugmentedIso_hom_right]
      change F.map (resolutionHom f).right ≫ 𝟙 (F.obj B.A) =
        𝟙 (F.obj A.A) ≫ (resolutionHom (M.lift.map f)).right
      rw [resolutionHom_right, resolutionHom_right]
      change F.map f.f ≫ 𝟙 (F.obj B.A) = 𝟙 (F.obj A.A) ≫ F.map f.f
      exact (Category.comp_id (F.map f.f)).trans (Category.id_comp (F.map f.f)).symm)

end CategoryTheory.Monad.StrongEMBaseChange
