/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleBiproductModels
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# Pointwise biproducts of cofibrant right DG modules

Take the biproduct of cochain complexes at each object. Its two diagonal actions commute with
Hom differentials, since they are obtained by pre- and postcomposing with chain maps.
Against a trivial fibration, lift the restrictions of a map to the two summands separately.
The pointwise coproduct descents assemble into a DG module morphism giving the required lift.

For DG modules and their projective models see B. Keller, *Deriving DG categories*, §§1–3.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open CochainComplex.HomComplex HomologicalComplex

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

set_option backward.isDefEq.respectTransparency false

private abbrev valAt {k : Type u} [Field k] {C : DGCat k} (M : RightModule k C) (x : Cᵒᵖ) :=
  M.toEnrichedFunctor.obj x

private def action {k : Type u} [Field k] {C : DGCat k} (M N : RightModule k C)
    {x y : Cᵒᵖ} (n : ℤ) :
    DGHom k n x y →ₗ[k] Cochain (valAt M x ⊞ valAt N x) (valAt M y ⊞ valAt N y) n :=
  (mapLinearOver k biprod.fst biprod.inl n).comp (M.toEnrichedFunctor.dgMap n) +
    (mapLinearOver k biprod.snd biprod.inr n).comp (N.toEnrichedFunctor.dgMap n)

private theorem action_v {k : Type u} [Field k] {C : DGCat k} (M N : RightModule k C)
    {x y : Cᵒᵖ} {n : ℤ} (a : DGHom k n x y) (i j : ℤ) (h : i + n = j) :
    (action M N n a).v i j h =
      (biprod.fst : valAt M x ⊞ valAt N x ⟶ _).f i ≫
        (M.toEnrichedFunctor.dgMap n a : Cochain _ _ n).v i j h ≫
        (biprod.inl : _ ⟶ valAt M y ⊞ valAt N y).f j +
      (biprod.snd : valAt M x ⊞ valAt N x ⟶ _).f i ≫
        (N.toEnrichedFunctor.dgMap n a : Cochain _ _ n).v i j h ≫
        (biprod.inr : _ ⟶ valAt M y ⊞ valAt N y).f j := by
  rw [show (action M N n a) = mapLinearOver k biprod.fst biprod.inl n
      (M.toEnrichedFunctor.dgMap n a) + mapLinearOver k biprod.snd biprod.inr n
      (N.toEnrichedFunctor.dgMap n a) from rfl, Cochain.add_v, mapLinearOver_v, mapLinearOver_v]

private def sumModule {k : Type u} [Field k] {C : DGCat k} (M N : RightModule k C) :
    RightModule k C := by
  refine ⟨EnrichedFunctor.ofDGMap (fun x ↦ valAt M x ⊞ valAt N x) (action M N) ?_ ?_ ?_⟩
  · intro x y n a
    have comm (U : RightModule k C) : U.toEnrichedFunctor.dgMap (n + 1) (dgDifferential k n a) =
        δ n (n + 1) (U.toEnrichedFunctor.dgMap n a : Cochain _ _ n) :=
      (U.toEnrichedFunctor.dgMap_dgDifferential a).trans (dgDifferential_linearHomComplex k n _)
    refine Eq.trans ?_ (dgDifferential_linearHomComplex (F := valAt M x ⊞ valAt N x)
      (G := valAt M y ⊞ valAt N y) k n (action M N n a)).symm
    change mapLinearOver k biprod.fst biprod.inl (n + 1)
          (M.toEnrichedFunctor.dgMap (n + 1) (dgDifferential k n a)) +
        mapLinearOver k biprod.snd biprod.inr (n + 1)
          (N.toEnrichedFunctor.dgMap (n + 1) (dgDifferential k n a)) =
      δ n (n + 1) (mapLinearOver k biprod.fst biprod.inl n (M.toEnrichedFunctor.dgMap n a) +
        mapLinearOver k biprod.snd biprod.inr n (N.toEnrichedFunctor.dgMap n a) :
        Cochain (valAt M x ⊞ valAt N x) (valAt M y ⊞ valAt N y) n)
    rw [comm M, comm N, mapLinearOver_δ, mapLinearOver_δ, δ_add]
  · intro x
    apply Cochain.ext₀
    intro i
    change (action M N 0 (dgId k x)).v i i _ = _
    rw [action_v M N (dgId k x) i i (add_zero i), M.toEnrichedFunctor.dgMap_dgId,
      N.toEnrichedFunctor.dgMap_dgId]
    simp only [dgId_linearHomComplex, Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp]
    exact biprod_total_f _ _ _
  · intro x y z p q n a b h
    apply Cochain.ext
    intro i j hij
    have hj : (i + p) + q = j := by omega
    rw [dgComp_v k _ _ h i (i + p) j rfl hj]
    change (action M N n (dgComp k a b h)).v i j hij =
      (p * q).negOnePow • ((action M N p a).v i (i + p) rfl ≫ (action M N q b).v (i + p) j hj)
    rw [action_v M N (dgComp k a b h), action_v M N a, action_v M N b,
      M.toEnrichedFunctor.dgMap_dgComp, N.toEnrichedFunctor.dgMap_dgComp,
      dgComp_v k _ _ h i (i + p) j rfl hj, dgComp_v k _ _ h i (i + p) j rfl hj]
    simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Units.smul_def, smul_add]

private theorem sumMap {k : Type u} [Field k] {C : DGCat k} (M N : RightModule k C)
    {x y : Cᵒᵖ} {n : ℤ} (a : DGHom k n x y) :
    (sumModule M N).toEnrichedFunctor.dgMap n a = action M N n a := by
  unfold sumModule
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

private abbrev Natural {k : Type u} [Field k] {C : DGCat k} {M N : RightModule k C}
    (η : ∀ x, valAt M x ⟶ valAt N x) :=
  ∀ {x y : Cᵒᵖ} (n : ℤ) (a : DGHom k n x y) (i j : ℤ) (h : i + n = j),
    (M.toEnrichedFunctor.dgMap n a : Cochain _ _ n).v i j h ≫ (η y).f j =
      (η x).f i ≫ (N.toEnrichedFunctor.dgMap n a : Cochain _ _ n).v i j h

private def ofComponents {k : Type u} [Field k] {C : DGCat k} {M N : RightModule k C}
    (η : ∀ x, valAt M x ⟶ valAt N x) (hη : Natural (M := M) (N := N) η) : M ⟶ N := by
  refine DGNatTrans.ofDGApp (fun x ↦ Cochain.ofHom (η x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).2 (by rw [dgDifferential_linearHomComplex, δ_ofHom])
  · intro x y n a
    apply Cochain.ext
    intro i j h
    simpa only [dgComp_linearHomComplex, mul_zero, zero_mul, Int.negOnePow_zero, one_smul,
      Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v] using! hη n a i j h

private theorem component_ofComponents {k : Type u} [Field k] {C : DGCat k}
    {M N : RightModule k C} (η : ∀ x, valAt M x ⟶ valAt N x)
    (hη : Natural (M := M) (N := N) η) (x : Cᵒᵖ) :
    moduleComponent (ofComponents η hη) x = η x := by
  ext1 i
  change ((ofComponents η hη).dgApp x : Cochain _ _ 0).v i i _ = _
  unfold ofComponents
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | exact Cochain.ofHom_v (η x) i

private theorem natural_component {k : Type u} [Field k] {C : DGCat k} {M N : RightModule k C}
    (f : M ⟶ N) : Natural (M := M) (N := N) (moduleComponent f) := by
  intro x y n a i j h
  have e := Cochain.congr_v (f.dgComp_dgMap_dgApp a) i j h
  simpa only [dgComp_linearHomComplex, mul_zero, zero_mul, Int.negOnePow_zero, one_smul,
    Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v] using! e

private def pointwise {k : Type u} [Field k] {C : DGCat k} (M N : RightModule k C) :
    ModuleBiproductModel M N where
  module := sumModule M N
  valueIso _ := Iso.refl _
  action_eq x y p r a := by simp [sumMap, action_v, biproductActionDegree]
  inl := ofComponents (M := M) (N := sumModule M N) (fun _ ↦ biprod.inl) (by
    intro x y n a i j h
    simp [sumMap, action_v, Preadditive.comp_add])
  inr := ofComponents (M := N) (N := sumModule M N) (fun _ ↦ biprod.inr) (by
    intro x y n a i j h
    simp [sumMap, action_v, Preadditive.comp_add])
  fst := ofComponents (M := sumModule M N) (N := M) (fun _ ↦ biprod.fst) (by
    intro x y n a i j h
    simp [sumMap, action_v, Preadditive.add_comp, Category.assoc])
  snd := ofComponents (M := sumModule M N) (N := N) (fun _ ↦ biprod.snd) (by
    intro x y n a i j h
    simp [sumMap, action_v, Preadditive.add_comp, Category.assoc])
  inl_eq x := by simp [component_ofComponents]
  inr_eq x := by simp [component_ofComponents]
  fst_eq x := by simp [component_ofComponents]
  snd_eq x := by simp [component_ofComponents]

private def desc {k : Type u} [Field k] {C : DGCat k} {M N V : RightModule k C}
    (a : M ⟶ V) (b : N ⟶ V) : sumModule M N ⟶ V :=
  ofComponents (fun x ↦ biprod.desc (moduleComponent a x) (moduleComponent b x)) (by
    intro x y n f i j h
    apply biprodX_ext_from
    · simpa [sumMap, action_v, Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
        using! natural_component a n f i j h
    · simpa [sumMap, action_v, Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
        using! natural_component b n f i j h)

private theorem cofibrant_sum {k : Type u} [Field k] {C : DGCat k} (M N : DGDerivedModules k C) :
    IsCofibrantModule (sumModule M.obj N.obj) := by
  intro V W p hp f
  let P := pointwise M.obj N.obj
  obtain ⟨a, ha⟩ := M.property V W p hp (P.inl ≫ f)
  obtain ⟨b, hb⟩ := N.property V W p hp (P.inr ≫ f)
  refine ⟨desc a b, DGNatTrans.ext_dgApp fun x ↦ ?_⟩
  suffices e : moduleComponent (desc a b ≫ p) x = moduleComponent f x by
    apply Cochain.ext₀
    intro i
    exact congrArg (fun t ↦ HomologicalComplex.Hom.f t i) e
  rw [moduleComponent_comp]
  have hd : moduleComponent (desc a b) x =
      biprod.desc (moduleComponent a x) (moduleComponent b x) := by
    unfold desc
    generalize_proofs
    apply component_ofComponents
    assumption
  rw [hd]
  apply biprod.hom_ext'
  · have hl := P.inl_eq x
    change moduleComponent P.inl x ≫ 𝟙 _ = _ at hl
    rw [Category.comp_id] at hl
    have e := congrArg (fun t ↦ moduleComponent t x) ha
    rw [moduleComponent_comp, moduleComponent_comp, hl] at e
    simpa only [← Category.assoc, biprod.inl_desc] using! e
  · have hr := P.inr_eq x
    change moduleComponent P.inr x ≫ 𝟙 _ = _ at hr
    rw [Category.comp_id] at hr
    have e := congrArg (fun t ↦ moduleComponent t x) hb
    rw [moduleComponent_comp, moduleComponent_comp, hr] at e
    simpa only [← Category.assoc, biprod.inr_desc] using! e

/-- Projective module biproducts have all four native structural maps and block actions fixed. -/
public def dg_module_biproduct (k : Type u) [Field k] (C : DGCat k)
    (M N : DGDerivedModules k C) : CofibrantBiproductModel M N where
  toModuleBiproductModel := pointwise M.obj N.obj
  cofibrant := cofibrant_sum M N

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
