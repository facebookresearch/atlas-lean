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
`S`-algebra using the iterated comparison of monad powers. As natural transformations of
augmented resolution functors, these comparisons respect the identity and composition
comparisons for carrier whiskering and algebra lift, and intertwine compatible carrier 2-cells.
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

/-- The inverse augmented comparison is also the identity on the augmentation target. -/
@[simp]
theorem resolutionAugmentedIso_inv_right (A : T.Algebra) :
    (M.resolutionAugmentedIso A).inv.right = 𝟙 (F.obj A.A) := rfl

private theorem nativeMapApp {A B : T.Algebra} (f : A ⟶ B) (n : ℕ) :
    (resolutionHom f).left.app (op (SimplexCategory.mk n)) =
      T.map ((monadPow T n).map f.f) := by
  rw [resolutionHom_left]
  change ((twoSidedBarHom (𝟙 (RightModule.regular T)) (algebraLeftModuleHom f)).app
    (op (SimplexCategory.mk n))).app ⟨PUnit.unit⟩ = _
  rw [twoSidedBarHom_app_app_op_mk, algebraLeftModuleHom_f_app]
  exact Category.comp_id (T.map ((monadPow T n).map f.f))

private theorem nativeMap {A B : T.Algebra} (f : A ⟶ B) (n : ℕ) :
    CommSq ((monadPow T (n + 1)).map f.f) (successorIso T n A.A).hom
      (successorIso T n B.A).hom ((resolutionHom f).left.app (op (SimplexCategory.mk n))) := by
  rw [nativeMapApp]
  exact ⟨monadPow_succ_obj_eq_naturality T n f.f⟩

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

section TwoCell

variable {F₁ F₂ : C ⥤ D} {M₁ : StrongEMBaseChange T S F₁}
  {M₂ : StrongEMBaseChange T S F₂}

private theorem cross_twoCell (α : EMBaseChange.TwoCell M₁.toEMBaseChange M₂.toEMBaseChange)
    (n : ℕ) (X : C) :
    CommSq (M₁.cross n X).hom (α.carrier.app ((monadPow T n).obj X))
      ((monadPow S n).map (α.carrier.app X)) (M₂.cross n X).hom := by
  induction n generalizing X with
  | zero =>
    constructor
    change 𝟙 (F₁.obj X) ≫ α.carrier.app X = α.carrier.app X ≫ 𝟙 (F₂.obj X)
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ n ih =>
    have step : CommSq (M₁.comparisonIso.app X).hom (S.map (α.carrier.app X))
        (α.carrier.app (T.obj X)) (M₂.comparisonIso.app X).hom :=
      ⟨(α.compatibility_app X).symm⟩
    exact (ih (T.obj X)).horiz_comp ((step.horiz_inv).map (monadPow S n))

/-- A compatible carrier 2-cell intertwines the native augmented bar comparisons. On the
postcomposed resolutions it acts by its carrier natural transformation; on the transported
resolutions it acts by its Eilenberg–Moore lift. -/
theorem resolutionAugmentedNatIso_twoCell
    (α : EMBaseChange.TwoCell M₁.toEMBaseChange M₂.toEMBaseChange) :
    Functor.whiskerLeft (resolutionAugmentedFunctor (T := T))
        ((SimplicialObject.Augmented.whiskering C D).map α.carrier) ≫
      M₂.resolutionAugmentedNatIso.hom =
    M₁.resolutionAugmentedNatIso.hom ≫
      Functor.whiskerRight α.lift (resolutionAugmentedFunctor (T := S)) := by
  apply NatTrans.ext
  funext A
  refine SimplicialObject.Augmented.hom_ext _ _ ?_ ?_
  · apply NatTrans.ext
    funext Δ
    obtain ⟨⟨n⟩⟩ := Δ
    let p := (successorIso T n A.A).inv
    have initial : CommSq (F₁.map p) (α.carrier.app (T.obj ((monadPow T n).obj A.A)))
        (α.carrier.app ((monadPow T (n + 1)).obj A.A)) (F₂.map p) :=
      ⟨α.carrier.naturality p⟩
    exact (((initial.horiz_comp (cross_twoCell α (n + 1) A.A)).horiz_comp
      (nativeMap (α.lift.app A) n).flip).w).symm
  · change α.carrier.app A.A ≫ 𝟙 (F₂.obj A.A) =
      𝟙 (F₁.obj A.A) ≫ (resolutionHom (α.lift.app A)).right
    rw [resolutionHom_right]
    exact (Category.comp_id (α.carrier.app A.A)).trans (Category.id_comp _).symm

end TwoCell

private theorem cross_id (n : ℕ) (X : C) :
    ((StrongEMBaseChange.id T).cross n X).hom = 𝟙 ((monadPow T n).obj X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [cross_hom_succ, ih]
    have inv_id : ((StrongEMBaseChange.id T).comparisonIso.app X).inv = 𝟙 (T.obj X) := by
      apply (cancel_mono ((StrongEMBaseChange.id T).comparisonIso.app X).hom).mp
      exact (Iso.inv_hom_id _).trans (Category.id_comp (𝟙 (T.obj X))).symm
    rw [inv_id]
    exact (Category.id_comp _).trans ((monadPow T n).map_id _)

/-- The augmented bar comparison for identity base change agrees with the canonical unitors
for carrier whiskering and for algebra transport. -/
theorem resolutionAugmentedNatIso_id (T : Monad C) :
    (StrongEMBaseChange.id T).resolutionAugmentedNatIso.hom ≫
      Functor.whiskerRight (StrongEMBaseChange.liftIdIso T).hom
        (resolutionAugmentedFunctor (T := T)) =
    Functor.whiskerLeft (resolutionAugmentedFunctor (T := T))
        (SimplicialObject.Augmented.whiskeringObjIdIso (C := C)).hom ≫
      (Functor.rightUnitor (resolutionAugmentedFunctor (T := T))).hom ≫
      (Functor.leftUnitor (resolutionAugmentedFunctor (T := T))).inv := by
  apply NatTrans.ext
  funext A
  refine SimplicialObject.Augmented.hom_ext _ _ ?_ ?_
  · apply NatTrans.ext
    funext Δ
    obtain ⟨⟨n⟩⟩ := Δ
    change ((StrongEMBaseChange.id T).resolutionDegreeIso A n).hom ≫
        (resolutionHom ((StrongEMBaseChange.liftIdIso T).hom.app A)).left.app
          (op (SimplexCategory.mk n)) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [nativeMapApp]
    change (((successorIso T n A.A).inv ≫ ((StrongEMBaseChange.id T).cross (n + 1) A.A).hom) ≫
        (successorIso T n A.A).hom) ≫ T.map ((monadPow T n).map (𝟙 A.A)) =
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [cross_id]
    simp only [Category.comp_id, Iso.inv_hom_id, Functor.map_id]
  · change 𝟙 A.A ≫ (resolutionHom ((StrongEMBaseChange.liftIdIso T).hom.app A)).right =
      𝟙 A.A ≫ 𝟙 A.A ≫ 𝟙 A.A
    rw [resolutionHom_right]
    change 𝟙 A.A ≫ 𝟙 A.A = 𝟙 A.A ≫ 𝟙 A.A ≫ 𝟙 A.A
    simp only [Category.id_comp]

section Composition

universe uE vE
variable {E : Type uE} [Category.{vE} E] {U : Monad E} {G : D ⥤ E}
variable (N : StrongEMBaseChange S U G)

private theorem inv_comp (X : C) :
    ((M.comp N).comparisonIso.app X).inv =
      G.map ((M.comparisonIso.app X).inv) ≫ (N.comparisonIso.app (F.obj X)).inv := by
  apply (cancel_mono ((M.comp N).comparisonIso.app X).hom).mp
  rw [Iso.inv_hom_id]
  change 𝟙 _ = (G.map ((M.comparisonIso.app X).inv) ≫
    (N.comparisonIso.app (F.obj X)).inv) ≫
      (N.comparisonIso.app (F.obj X)).hom ≫ G.map ((M.comparisonIso.app X).hom)
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id]

private theorem cross_comp (n : ℕ) (X : C) :
    ((M.comp N).cross n X).hom = G.map (M.cross n X).hom ≫ (N.cross n (F.obj X)).hom := by
  induction n generalizing X with
  | zero =>
    change 𝟙 (G.obj (F.obj X)) = G.map (𝟙 (F.obj X)) ≫ 𝟙 (G.obj (F.obj X))
    rw [G.map_id, Category.comp_id]
  | succ n ih =>
    rw [cross_hom_succ, cross_hom_succ M n X, cross_hom_succ N n (F.obj X),
      ih (T.obj X), M.inv_comp N X, G.map_comp, (monadPow U n).map_comp]
    have move := crossMonadPowerIso_naturality S U G N.comparisonIso.symm n
      ((M.comparisonIso.app X).inv)
    simp only [Category.assoc]
    exact congrArg (G.map (M.cross n (T.obj X)).hom ≫ ·)
      ((reassoc_of% move.symm) _)

private theorem degree_comp (A : T.Algebra) (n : ℕ) :
    ((M.comp N).resolutionDegreeIso A n).hom =
      G.map (M.resolutionDegreeIso A n).hom ≫
        (N.resolutionDegreeIso (M.lift.obj A) n).hom := by
  change (G.map (F.map (successorIso T n A.A).inv) ≫ ((M.comp N).cross (n + 1) A.A).hom) ≫
      (successorIso U n (G.obj (F.obj A.A))).hom =
    G.map ((F.map (successorIso T n A.A).inv ≫ (M.cross (n + 1) A.A).hom) ≫
        (successorIso S n (F.obj A.A)).hom) ≫
      (G.map (successorIso S n (F.obj A.A)).inv ≫ (N.cross (n + 1) (F.obj A.A)).hom) ≫
        (successorIso U n (G.obj (F.obj A.A))).hom
  rw [M.cross_comp N, G.map_comp, G.map_comp]
  simp only [Category.assoc]
  rw [← G.map_comp_assoc (successorIso S n (F.obj A.A)).hom (successorIso S n (F.obj A.A)).inv,
    Iso.hom_inv_id, G.map_id, Category.id_comp]

/-- Comparison along a composite strong base change agrees with successive comparisons,
using the native compositors for carrier whiskering and for Eilenberg–Moore lift. -/
theorem resolutionAugmentedNatIso_comp :
    (M.comp N).resolutionAugmentedNatIso.hom ≫
      Functor.whiskerRight (M.liftCompIso N).hom (resolutionAugmentedFunctor (T := U)) =
    Functor.whiskerLeft (resolutionAugmentedFunctor (T := T))
        (SimplicialObject.Augmented.whiskeringObjCompIso F G).hom ≫
      Functor.whiskerRight M.resolutionAugmentedNatIso.hom
        (SimplicialObject.Augmented.whiskeringObj D E G) ≫
      Functor.whiskerLeft M.lift N.resolutionAugmentedNatIso.hom := by
  apply NatTrans.ext
  funext A
  refine SimplicialObject.Augmented.hom_ext _ _ ?_ ?_
  · apply NatTrans.ext
    funext Δ
    obtain ⟨⟨n⟩⟩ := Δ
    change ((M.comp N).resolutionDegreeIso A n).hom ≫
        (resolutionHom ((M.liftCompIso N).hom.app A)).left.app (op (SimplexCategory.mk n)) =
      𝟙 _ ≫ G.map (M.resolutionDegreeIso A n).hom ≫
        (N.resolutionDegreeIso (M.lift.obj A) n).hom
    rw [nativeMapApp]
    change ((M.comp N).resolutionDegreeIso A n).hom ≫
        U.map ((monadPow U n).map (𝟙 (G.obj (F.obj A.A)))) = _
    let carrier := G.obj (F.obj A.A)
    have identity : U.map ((monadPow U n).map (𝟙 carrier)) =
        𝟙 (U.obj ((monadPow U n).obj carrier)) :=
      (congrArg U.toFunctor.map ((monadPow U n).map_id carrier)).trans (U.toFunctor.map_id _)
    have remove := (congrArg (((M.comp N).resolutionDegreeIso A n).hom ≫ ·) identity).trans
      (Category.comp_id ((M.comp N).resolutionDegreeIso A n).hom)
    have remove' := Category.id_comp
      (G.map (M.resolutionDegreeIso A n).hom ≫ (N.resolutionDegreeIso (M.lift.obj A) n).hom)
    exact remove.trans ((M.degree_comp N A n).trans remove'.symm)
  · change 𝟙 _ ≫ (resolutionHom ((M.liftCompIso N).hom.app A)).right =
      𝟙 _ ≫ G.map (𝟙 (F.obj A.A)) ≫ 𝟙 (G.obj (F.obj A.A))
    rw [resolutionHom_right]
    change 𝟙 _ ≫ 𝟙 (G.obj (F.obj A.A)) = 𝟙 _ ≫ G.map (𝟙 (F.obj A.A)) ≫ 𝟙 _
    simp only [Functor.map_id, Category.id_comp]

end Composition

end CategoryTheory.Monad.StrongEMBaseChange
