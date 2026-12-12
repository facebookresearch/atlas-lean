/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DivisorNativeOperations
import MathlibExt.AlgebraicGeometry.DivisorPullbackTensors
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.SheafTensorSections

/-!
# Sections of tensor products and pullbacks of line bundles

The tensor section is characterized on each open by evaluating the two sections at one.
The same description identifies the action of the native coherence maps on these sections.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.DivisorNativeOperations

open CategoryTheory CategoryTheory.MonoidalCategory Opposite _root_.AlgebraicGeometry
open CoherentCurveLinearSeries AlgebraicLineBundleFamilies LineBundleTaskContracts
open DeligneFaltingsCategories ModuleTensorPullbackSections GeometricHiggsFamilies
open scoped TensorProduct

/-- Tensor and inverse image take line bundles to line bundles, and the pullback of the unit is
canonically isomorphic to the unit.

Sources: Borne–Vistoli, *Parabolic sheaves on logarithmic schemes*, Definition 3.1. -/
public theorem lineLanding : Landing where
  tensor_line _ L M := L.line.moduleTensor M.line
  pullback_line f L := L.line.pullback f
  pullback_unit f := (pullbackStructureModuleIso f).isIso_hom

private abbrev ev {X : Scheme.{0}} {L M : X.Modules} (a : L ⟶ M) (U : X.Opens) (s : Γ(L, U)) :
    Γ(M, U) := (a.val.app (op U)).hom s

private lemma ev_comp {X : Scheme.{0}} {L M N : X.Modules} (a : L ⟶ M) (b : M ⟶ N)
    (U : X.Opens) (s : Γ(L, U)) : ev (a ≫ b) U s = ev b U (ev a U s) := rfl

private lemma section_ext {X : Scheme.{0}} {M : X.Modules} {s t : Section M}
    (h : ∀ U : X.Opens, ev s U 1 = ev t U 1) : s = t := by
  apply M.unitHomEquiv.injective
  ext U
  exact h U.unop

private lemma left_pure {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) :
    ev (tensorLeftUnit X M).hom U (localTensor _ _ U r m) = r • m := by
  let adj := NativeTensorComparisons.moduleAdjunction X
  have h := (adj.homEquiv _ M).apply_symm_apply (λ_ ((forgetModules X).obj M)).hom
  exact congrArg (fun q ↦ q.app' (op U) (r ⊗ₜ[Γ(X, U)] m)) h

private lemma right_pure {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (m : Γ(M, U))
    (r : Γ(X, U)) : ev (tensorRightUnit X M).hom U (localTensor _ _ U m r) = r • m := by
  let adj := NativeTensorComparisons.moduleAdjunction X
  have h := (adj.homEquiv _ M).apply_symm_apply (ρ_ ((forgetModules X).obj M)).hom
  exact congrArg (fun q ↦ q.app' (op U) (m ⊗ₜ[Γ(X, U)] r)) h

private lemma swap_pure {X : Scheme.{0}} (L M : X.Modules) (U : X.Opens) (l : Γ(L, U))
    (m : Γ(M, U)) : ev (tensorSwap X L M).hom U (localTensor _ _ U l m) =
      localTensor _ _ U m l :=
  NativeTensorComparisons.unit_naturality_apply X
    (β_ ((forgetModules X).obj L) ((forgetModules X).obj M)).hom (op U) (l ⊗ₜ[Γ(X, U)] m)

private lemma diagonal_one (X : Scheme.{0}) (U : X.Opens) :
    ev (tensorLeftUnit X (structureModule X)).inv U 1 = localTensor _ _ U 1 1 := by
  have h := left_pure (structureModule X) U 1 1
  rw [one_smul] at h
  calc
    _ = ev (tensorLeftUnit X (structureModule X)).inv U
        (ev (tensorLeftUnit X (structureModule X)).hom U (localTensor _ _ U 1 1)) :=
      congrArg _ h.symm
    _ = _ := by rw [← ev_comp, Iso.hom_inv_id]; rfl

private lemma tensor_one {X : Scheme.{0}} (L M : DivisorObject X) (U : X.Opens) :
    ev (tensor lineLanding X L M).sectionMap U 1 =
      localTensor L.module M.module U (ev L.sectionMap U 1) (ev M.sectionMap U 1) := by
  change ev (tensorMap L.sectionMap M.sectionMap) U
    (ev (tensorLeftUnit X (structureModule X)).inv U 1) = _
  rw [diagonal_one]
  exact SheafTensorSections.tensorMap_tensorSection X _ _ U _ _ _ _

private lemma pull_map {X Y : Scheme.{0}} (f : X ⟶ Y) {M N : Y.Modules} (a : M ⟶ N)
    (U : Y.Opens) (s : Γ(M, U)) :
    ev ((Scheme.Modules.pullback f).map a) (f ⁻¹ᵁ U) (localPullback f M U s) =
      localPullback f N U (ev a U s) :=
  (congrArg (fun b ↦ ev b U s) ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)).symm

private lemma pull_unit {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (r : Γ(Y, U)) :
    ev (pullbackStructureModuleIso f).hom (f ⁻¹ᵁ U) (localPullback f _ U r) = f.app U r := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  exact congrArg (fun a ↦ ev a U r) h

private lemma pull_one {X Y : Scheme.{0}} (f : X ⟶ Y) (L : DivisorObject Y) (U : Y.Opens) :
    ev (pullback lineLanding f L).sectionMap (f ⁻¹ᵁ U) 1 =
      localPullback f L.module U (ev L.sectionMap U 1) := by
  have h := pull_unit f U 1
  rw [map_one] at h
  change ev ((Scheme.Modules.pullback f).map L.sectionMap) _ (ev (pullbackStructureModuleIso f).inv _ 1) = _
  conv_lhs => rw [← h, ← ev_comp, Iso.hom_inv_id]
  exact pull_map f L.sectionMap U 1

private lemma section_ext_preimage {X Y : Scheme.{0}} (f : X ⟶ Y) {M : X.Modules}
    {s t : Section M} (h : ∀ U : Y.Opens, ev s (f ⁻¹ᵁ U) 1 = ev t (f ⁻¹ᵁ U) 1) : s = t := by
  apply M.unitHomEquiv.injective
  apply (SheafOfModules.bijective_pushforwardSections f.toRingCatSheafHom M).injective
  ext U
  exact h U.unop

private lemma compare_preimage {X Y : Scheme.{0}} (f : X ⟶ Y) (P : PullbackTensorData f)
    (M N : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    ev (P.comparison M N).hom (f ⁻¹ᵁ U) (localPullback f _ U (localTensor M N U s t)) =
      localTensor _ _ _ (localPullback f M U s) (localPullback f N U t) := by
  simpa [localPullbackOn] using P.local_normalization M N U (f ⁻¹ᵁ U) le_rfl s t

/-- The canonical unit, swap, associativity and pullback comparison isomorphisms preserve the
chosen sections on invertible sheaves.

Sources: Borne–Vistoli, *Parabolic sheaves on logarithmic schemes*, Definition 3.1. -/
public theorem sectionCoherence : Coherence lineLanding where
  left_unit X L := by
    apply section_ext; intro U
    rw [ev_comp, tensor_one, left_pure]
    exact one_smul _ _
  right_unit X L := by
    apply section_ext; intro U
    rw [ev_comp, tensor_one, right_pure]
    exact one_smul _ _
  symmetry X L M := by
    apply section_ext; intro U
    rw [ev_comp, tensor_one, swap_pure, tensor_one]
  tripleLeft_iso _ _ _ _ := inferInstance
  tripleRight_iso _ _ _ _ := inferInstance
  associativity X L M N := by
    apply section_ext; intro U
    change ev (NativeTensorComparisons.tensorAssociator X L.module M.module N.module).hom U
      (ev (tensor lineLanding X (tensor lineLanding X L M) N).sectionMap U 1) = _
    simp only [tensor_one]
    exact NativeTensorComparisons.tensorAssociator_hom_apply_tmul X _ _ _ (op U) _ _ _
  pullbackTensor f P L M := by
    apply (Iso.comp_inv_eq _).2
    apply section_ext_preimage f; intro U
    rw [ev_comp, tensor_one, pull_one, pull_one, pull_one, tensor_one, compare_preimage]

/- A bracketed product of sheafified tensors is generated by local pure tensors of its leaves:
sheafifying the corresponding product of presheaves only once gives the same object. -/
private inductive Bracket (X : Scheme.{0}) where
  | leaf (M : X.Modules)
  | pair (a b : Bracket X)

namespace Bracket

variable {X : Scheme.{0}}

private def sheaf : Bracket X → X.Modules
  | .leaf M => M
  | .pair a b => moduleTensor X a.sheaf b.sheaf

private def pre : Bracket X → ModulePresheaves X
  | .leaf M => (forgetModules X).obj M
  | .pair a b => a.pre ⊗ b.pre

private def unit : (a : Bracket X) → a.pre ⟶ (forgetModules X).obj a.sheaf
  | .leaf _ => 𝟙 _
  | .pair a b => (a.unit ⊗ₘ b.unit) ≫ (NativeTensorComparisons.moduleAdjunction X).unit.app _

private theorem unit_local : ∀ a : Bracket X, NativeTensorComparisons.localIso X a.unit
  | .leaf _ => (NativeTensorComparisons.localIso X).id_mem _
  | .pair a b => (NativeTensorComparisons.localIso X).comp_mem _ _
      ((NativeTensorComparisons.localIso X).tensorHom_mem _ _ a.unit_local b.unit_local)
      (NativeTensorComparisons.unit_localIso X _)

private def Family (U : X.Opens) : Bracket X → Type
  | .leaf M => Γ(M, U)
  | .pair a b => Family U a × Family U b

private def raw (U : X.Opens) : (a : Bracket X) → Family U a → a.pre.obj (op U)
  | .leaf _, s => s
  | .pair a b, (s, t) => raw U a s ⊗ₜ[Γ(X, U)] raw U b t

private def pure (U : X.Opens) : (a : Bracket X) → Family U a → Γ(a.sheaf, U)
  | .leaf _, s => s
  | .pair a b, (s, t) => localTensor _ _ U (pure U a s) (pure U b t)

private lemma unit_raw (U : X.Opens) (a : Bracket X) (p : Family U a) :
    a.unit.app' (op U) (raw U a p) = pure U a p := by
  induction a with
  | leaf => rfl
  | pair a b ha hb =>
    obtain ⟨s, t⟩ := p
    change localTensor _ _ U (a.unit.app' (op U) (raw U a s)) (b.unit.app' (op U) (raw U b t)) = _
    rw [ha, hb]
    rfl

private lemma induction_raw (U : X.Opens) (a : Bracket X) (P : a.pre.obj (op U) → Prop)
    (zero : P 0) (pure : ∀ p, P (raw U a p)) (add : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x := by
  induction a with
  | leaf => exact pure
  | pair a b ha hb =>
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact zero
    | add x y hx hy => exact add x y hx hy
    | tmul x y =>
      refine ha (fun x ↦ P (x ⊗ₜ[Γ(X, U)] y)) (by simpa using zero) (fun p ↦ ?_)
        (fun a b h k ↦ by simpa only [TensorProduct.add_tmul] using add _ _ h k) x
      refine hb (fun y ↦ P (raw U a p ⊗ₜ[Γ(X, U)] y)) (by simpa using zero)
        (fun q ↦ pure (p, q)) (fun a b h k ↦ ?_) y
      simpa only [TensorProduct.tmul_add] using add _ _ h k

private lemma hom_ext (a : Bracket X) {M : X.Modules} {f g : a.sheaf ⟶ M}
    (h : ∀ U p, ev f U (pure U a p) = ev g U (pure U a p)) : f = g := by
  let adj := NativeTensorComparisons.moduleAdjunction X
  let k := (adj.homEquiv _ _).symm a.unit
  haveI : IsIso ((sheafifyModules X).map a.unit) :=
    (NativeTensorComparisons.localIso_iff X _).1 a.unit_local
  haveI : IsIso k := by
    change IsIso ((sheafifyModules X).map a.unit ≫ adj.counit.app _)
    dsimp only [adj, NativeTensorComparisons.moduleAdjunction]
    infer_instance
  apply (cancel_epi k).1
  apply (adj.homEquiv _ M).injective
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
  simp only [k, Equiv.apply_symm_apply]
  ext1 U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  apply induction_raw U.unop a
  · simp
  · intro p
    change ev f U.unop (a.unit.app' U (raw U.unop a p)) = ev g U.unop (a.unit.app' U (raw U.unop a p))
    rw [unit_raw]; exact h _ _
  · intro x y hx hy
    simpa only [map_add, hx, hy]

end Bracket

private lemma mod_comp {X : Scheme.{0}} {L M N : DivisorObject X} (k : L ⟶ M) (h : M ⟶ N) :
    (k ≫ h).iso.hom = k.iso.hom ≫ h.iso.hom := rfl

private lemma mod_id {X : Scheme.{0}} (L : DivisorObject X) : (𝟙 L).iso.hom = 𝟙 L.module := rfl

private lemma mod_inv {X : Scheme.{0}} {L M : DivisorObject X} (e : L ≅ M) :
    e.inv.iso.hom = e.hom.iso.inv :=
  congrArg Iso.inv (show DivisorObject.forget.mapIso e = e.hom.iso from Iso.ext rfl)

private lemma mod_tensor {X : Scheme.{0}} {A B C D : DivisorObject X} (a : A ⟶ B) (b : C ⟶ D) :
    (tensorHom lineLanding a b).iso.hom = tensorMap a.iso.hom b.iso.hom := rfl

private lemma ev_id {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ev (𝟙 M) U s = s := rfl

private lemma ev_tensor {X : Scheme.{0}} {A B C D : X.Modules} (a : A ⟶ B) (b : C ⟶ D)
    (U : X.Opens) (s : Γ(A, U)) (t : Γ(C, U)) :
    ev (tensorMap a b) U (localTensor A C U s t) = localTensor B D U (ev a U s) (ev b U t) :=
  SheafTensorSections.tensorMap_tensorSection X A C U a b s t

private lemma ev_assoc {X : Scheme.{0}} (A B C : DivisorObject X) (U : X.Opens) (s t u) :
    ev (associator lineLanding sectionCoherence X A B C).hom.iso.hom U
      (localTensor _ _ U (localTensor _ _ U s t) u) = localTensor _ _ U s (localTensor _ _ U t u) :=
  NativeTensorComparisons.tensorAssociator_hom_apply_tmul X _ _ _ (op U) s t u

private lemma ev_assoc_inv {X : Scheme.{0}} (A B C : DivisorObject X) (U : X.Opens) (s t u) :
    ev (associator lineLanding sectionCoherence X A B C).inv.iso.hom U
      (localTensor _ _ U s (localTensor _ _ U t u)) = localTensor _ _ U (localTensor _ _ U s t) u := by
  rw [mod_inv]
  exact NativeTensorComparisons.tensorAssociator_inv_apply_tmul X _ _ _ (op U) s t u

private lemma ev_left {X : Scheme.{0}} (M : DivisorObject X) (U : X.Opens) (r : Γ(X, U)) (t) :
    ev (leftUnitor lineLanding sectionCoherence X M).hom.iso.hom U (localTensor _ _ U r t) = r • t :=
  left_pure M.module U r t

private lemma ev_right {X : Scheme.{0}} (M : DivisorObject X) (U : X.Opens) (s) (r : Γ(X, U)) :
    ev (rightUnitor lineLanding sectionCoherence X M).hom.iso.hom U (localTensor _ _ U s r) = r • s :=
  right_pure M.module U s r

private lemma ev_swap {X : Scheme.{0}} (A B : DivisorObject X) (U : X.Opens) (s t) :
    ev (symmetry lineLanding sectionCoherence X A B).hom.iso.hom U (localTensor _ _ U s t) =
      localTensor _ _ U t s := swap_pure A.module B.module U s t

private lemma ev_smul {X : Scheme.{0}} {M N : X.Modules} (a : M ⟶ N) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(M, U)) : ev a U (r • s) = r • ev a U s := (a.val.app (op U)).hom.map_smul r s

private lemma balance {X : Scheme.{0}} (M N : X.Modules) (U : X.Opens) (r : Γ(X, U))
    (s : Γ(M, U)) (t : Γ(N, U)) : localTensor M N U s (r • t) = localTensor M N U (r • s) t :=
  (SheafTensorSections.tensorSection_smul_right X M N U r s t).trans
    (SheafTensorSections.tensorSection_smul_left X M N U r s t).symm

private abbrev atom {X : Scheme.{0}} (L : DivisorObject X) : Bracket X := .leaf L.module

local infixr:68 " ⊞ " => Bracket.pair

-- Reduce a divisor diagram to its value on the local pure tensors of the indicated bracketing.
local macro "on_pure " t:term : tactic => `(tactic|
  (apply DivisorObject.Hom.ext; apply Iso.ext; apply Bracket.hom_ext $t))

local macro "eval_pure" : tactic => `(tactic|
  simp only [Bracket.pure, mod_comp, ev_comp, mod_tensor, mod_id, ev_id, ev_tensor,
    ev_assoc, ev_assoc_inv, ev_swap, ev_left, ev_right, ev_smul])

private def fiberMonoidal (X : Scheme.{0}) : MonoidalCategory (DivisorObject X) := by
  letI := monoidalStruct lineLanding sectionCoherence X
  apply MonoidalCategory.ofTensorHom
  · intro A B; apply DivisorObject.Hom.ext; apply Iso.ext
    exact tensorMap_id X _ _
  · intros; rfl
  · intros; rfl
  · intros; apply DivisorObject.Hom.ext; apply Iso.ext
    exact (tensorMap_comp _ _ _ _).symm
  · intro A B C A' B' C' a b c
    on_pure ((atom A ⊞ atom B) ⊞ atom C)
    rintro U ⟨⟨s, t⟩, u⟩; eval_pure
  · intro A B a; on_pure (atom (.unitObject X) ⊞ atom A)
    rintro U ⟨r, s⟩; eval_pure
  · intro A B a; on_pure (atom A ⊞ atom (.unitObject X))
    rintro U ⟨s, r⟩; eval_pure
  · intro A B C D; on_pure (((atom A ⊞ atom B) ⊞ atom C) ⊞ atom D)
    rintro U ⟨⟨⟨s, t⟩, u⟩, v⟩; eval_pure
  · intro A B; on_pure ((atom A ⊞ atom (.unitObject X)) ⊞ atom B)
    rintro U ⟨⟨s, r⟩, t⟩; eval_pure
    exact balance _ _ _ _ _ _

local instance (X : Scheme.{0}) : MonoidalCategory (DivisorObject X) := fiberMonoidal X

private def fiberSymmetric (X : Scheme.{0}) : SymmetricCategory (DivisorObject X) where
  braiding := symmetry lineLanding sectionCoherence X
  braiding_naturality_right A k := by
    on_pure (atom A ⊞ atom _); rintro U ⟨s, t⟩; eval_pure
  braiding_naturality_left k C := by
    on_pure (atom _ ⊞ atom C); rintro U ⟨s, t⟩; eval_pure
  hexagon_forward A B C := by
    on_pure ((atom A ⊞ atom B) ⊞ atom C); rintro U ⟨⟨s, t⟩, u⟩; eval_pure
  hexagon_reverse A B C := by
    on_pure (atom A ⊞ atom B ⊞ atom C); rintro U ⟨s, t, u⟩; eval_pure
  symmetry A B := by
    on_pure (atom A ⊞ atom B); rintro U ⟨s, t⟩; eval_pure

private lemma ev_left_inv {X : Scheme.{0}} (A : DivisorObject X) (U : X.Opens) (s : Γ(A.module, U)) :
    ev (leftUnitor lineLanding sectionCoherence X A).inv.iso.hom U s = localTensor _ _ U 1 s := by
  rw [mod_inv]
  have h := left_pure A.module U 1 s
  rw [one_smul] at h
  calc
    _ = ev (tensorLeftUnit X A.module).inv U
        (ev (tensorLeftUnit X A.module).hom U (localTensor _ _ U 1 s)) := congrArg _ h.symm
    _ = _ := by rw [← ev_comp, Iso.hom_inv_id]; rfl

private lemma ev_right_inv {X : Scheme.{0}} (A : DivisorObject X) (U : X.Opens) (s : Γ(A.module, U)) :
    ev (rightUnitor lineLanding sectionCoherence X A).inv.iso.hom U s = localTensor _ _ U s 1 := by
  rw [mod_inv]
  have h := right_pure A.module U s 1
  rw [one_smul] at h
  calc
    _ = ev (tensorRightUnit X A.module).inv U
        (ev (tensorRightUnit X A.module).hom U (localTensor _ _ U s 1)) := congrArg _ h.symm
    _ = _ := by rw [← ev_comp, Iso.hom_inv_id]; rfl

private lemma pulled_ext {X Y : Scheme.{0}} (f : X ⟶ Y) (a : Bracket Y) {M : X.Modules}
    {k l : (Scheme.Modules.pullback f).obj a.sheaf ⟶ M}
    (h : ∀ U p, ev k (f ⁻¹ᵁ U) (localPullback f _ U (Bracket.pure U a p)) =
      ev l (f ⁻¹ᵁ U) (localPullback f _ U (Bracket.pure U a p))) : k = l := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  exact Bracket.hom_ext a h

private abbrev unitIso {X Y : Scheme.{0}} (f : X ⟶ Y) := asIso (pullbackUnit lineLanding f)
private abbrev tensorIso' {X Y : Scheme.{0}} (f : X ⟶ Y) (L M : DivisorObject Y) :=
  asIso (pullbackTensor lineLanding sectionCoherence f (nativePullbackTensor f) L M)

private lemma mod_δ {X Y : Scheme.{0}} (f : X ⟶ Y) (A B : DivisorObject Y) :
    (tensorIso' f A B).inv.iso.hom = ((nativePullbackTensor f).comparison A.module B.module).hom := by
  rw [mod_inv]; rfl

private lemma mod_η {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (unitIso f).inv.iso.hom = (pullbackStructureModuleIso f).hom := by rw [mod_inv]; rfl

private lemma mod_pull {X Y : Scheme.{0}} (f : X ⟶ Y) {A B : DivisorObject Y} (a : A ⟶ B) :
    ((pullbackFunctor lineLanding f).map a).iso.hom = (Scheme.Modules.pullback f).map a.iso.hom := rfl

local macro "on_pulled " f:term:max t:term : tactic => `(tactic|
  (apply DivisorObject.Hom.ext; apply Iso.ext; apply pulled_ext $f $t))

local macro "eval_pulled" : tactic => `(tactic|
  simp only [Bracket.pure, mod_comp, mod_δ, mod_η, mod_pull, mod_tensor, mod_id, ev_comp, ev_id,
    pull_map, ev_tensor, ev_assoc, ev_left_inv, ev_right_inv, compare_preimage, pull_unit, map_one])

private def inverseImageMonoidal {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (pullbackFunctor lineLanding f).Monoidal := by
  refine (Functor.CoreMonoidal.mk' (unitIso f) (tensorIso' f) ?_ ?_ ?_ ?_ ?_).toMonoidal
  · intro A B k C; on_pulled f (atom A ⊞ atom C); rintro U ⟨s, t⟩; eval_pulled
  · intro A B C k; on_pulled f (atom C ⊞ atom A); rintro U ⟨s, t⟩; eval_pulled
  · intro A B C; on_pulled f ((atom A ⊞ atom B) ⊞ atom C); rintro U ⟨⟨s, t⟩, u⟩; eval_pulled
  · intro M; on_pulled f (atom M); intro U s; eval_pulled
  · intro M; on_pulled f (atom M); intro U s; eval_pulled

private lemma id_apply {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ev ((Scheme.Modules.pullbackId X).hom.app M) U (localPullback (𝟙 X) M U s) = s := by
  have h := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)) (Scheme.Modules.pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  exact (congrArg (fun k ↦ ev k U s) h).symm

private lemma comp_apply {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (s : Γ(M, U)) :
    ev ((Scheme.Modules.pullbackComp f g).inv.app M) ((f ≫ g) ⁻¹ᵁ U) (localPullback (f ≫ g) M U s) =
      localPullback f _ (g ⁻¹ᵁ U) (localPullback g M U s) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  exact (congrArg (fun k ↦ ev k U s) h).symm

private def identityComparison (X : Scheme.{0}) : pullbackFunctor lineLanding (𝟙 X) ≅ 𝟭 (DivisorObject X) :=
  NatIso.ofComponents (fun M ↦ asIso (show pullback lineLanding (𝟙 X) M ⟶ M from
    ⟨(Scheme.Modules.pullbackId X).app M.module, by
      apply section_ext_preimage (𝟙 X); intro U
      rw [ev_comp, pull_one]; exact id_apply M.module U _⟩)) fun k ↦ by
    apply DivisorObject.Hom.ext; apply Iso.ext
    exact (Scheme.Modules.pullbackId X).hom.naturality k.iso.hom

private def compositeComparison {X Y Z : Scheme.{0}} (f : Z ⟶ Y) (g : Y ⟶ X) :
    pullbackFunctor lineLanding g ⋙ pullbackFunctor lineLanding f ≅ pullbackFunctor lineLanding (f ≫ g) :=
  NatIso.ofComponents (fun M ↦ asIso (show pullback lineLanding f (pullback lineLanding g M) ⟶
      pullback lineLanding (f ≫ g) M from
    ⟨(Scheme.Modules.pullbackComp f g).app M.module, by
      apply (Iso.eq_comp_inv _).1
      apply section_ext_preimage (f ≫ g); intro U
      change ev (pullback lineLanding f (pullback lineLanding g M)).sectionMap (f ⁻¹ᵁ (g ⁻¹ᵁ U)) 1 = _
      rw [pull_one, pull_one, ev_comp, pull_one]
      exact (comp_apply f g M.module U _).symm⟩)) fun k ↦ by
    apply DivisorObject.Hom.ext; apply Iso.ext
    exact (Scheme.Modules.pullbackComp f g).hom.naturality k.iso.hom

private def nativeRealization : Realization lineLanding sectionCoherence where
  monoidal := fiberMonoidal
  data_eq _ := rfl
  symmetric := fiberSymmetric
  unit_eq _ := rfl
  tensor_eq _ _ _ := rfl
  symmetry_eq _ _ _ := by simp
  pullbackTensorData := nativePullbackTensor
  pullbackMonoidal := inverseImageMonoidal
  pullback_unit _ := by simp [inverseImageMonoidal, unitIso]
  pullback_tensor _ _ _ := by simp [inverseImageMonoidal, tensorIso']
  pullbackIdentity := identityComparison
  identity_module _ _ := rfl
  pullbackComposition := compositeComparison
  composition_module _ _ _ := rfl

end MathlibExt.AlgebraicGeometry.DivisorNativeOperations

namespace WantedExt.AlgebraicGeometry.DivisorNativeOperations

open MathlibExt.AlgebraicGeometry.DivisorNativeOperations

/-- **Tensor products and pullbacks of line bundles with sections.** For a scheme $X$, let
`DivisorObject X` be the groupoid of line bundles on $X$ with a section, with section-preserving
isomorphisms (Borne–Vistoli, Definition 3.1). The data consist of: the facts that tensor products
of such line bundles, and their pullbacks along morphisms of schemes, are line bundles, and that
the canonical map from the pullback of the structure sheaf to the structure sheaf is an
isomorphism (`Landing`); the facts that the unitors, symmetry and associator of tensor products of
modules, and the comparisons of pullback with tensor products, preserve the sections
(`Coherence`); and (`Realization`) for every scheme $X$ a symmetric monoidal structure on
`DivisorObject X` whose tensor product, unit, unitors, associator and symmetry are the tensor
product of modules with the tensor product of the sections, the structure sheaf with its unit
section, and these module isomorphisms, and for every morphism $f$ of schemes a monoidal structure
on pullback along $f$ whose unit and tensor maps are the canonical ones, with pullback along
identities and along composites identified through the corresponding isomorphisms of module
pullbacks. -/
public noncomputable def nativeDivisors : NativeDivisors :=
  ⟨lineLanding, sectionCoherence, nativeRealization⟩

end WantedExt.AlgebraicGeometry.DivisorNativeOperations
