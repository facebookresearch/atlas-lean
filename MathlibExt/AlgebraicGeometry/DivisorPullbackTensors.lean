/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
import MathlibExt.Algebra.Category.ModuleCat.Presheaf.PullbackMonoidal
import MathlibExt.AlgebraicGeometry.SheafTensorSections

/-!
# Inverse image of the sheafified module tensor

Sheafification commutes with inverse image; inverse image of presheaves of modules is
strong monoidal. The two adjunction units compute the resulting comparison on local tensors.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

open CategoryTheory CategoryTheory.MonoidalCategory Opposite _root_.AlgebraicGeometry
open AlgebraicLineBundleFamilies LineBundleTaskContracts NativeTensorComparisons GeometricHiggsFamilies
open scoped TensorProduct

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

private abbrev pb := PresheafOfModules.PullbackMonoidal.pb (TopologicalSpace.Opens.map f.base) f.c
private abbrev pf := PresheafOfModules.PullbackMonoidal.pf (TopologicalSpace.Opens.map f.base) f.c
private abbrev pa := PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base) f.c
private abbrev sa := Scheme.Modules.pullbackPushforwardAdjunction f

private abbrev up (Z : Scheme.{0}) (A : ModulePresheaves Z) (U : Z.Opens) (s : A.obj (op U)) :=
  ((moduleAdjunction Z).unit.app A).app' (op U) s

private abbrev prePull (A : ModulePresheaves Y) (U : Y.Opens) (s : A.obj (op U)) :=
  ((pa f).unit.app A).app' (op U) s

private def interchange := SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom
private def pullIso := SheafOfModules.pullbackIso f.toRingCatSheafHom

private lemma interchange_apply (A : ModulePresheaves Y) (U : Y.Opens) (s : A.obj (op U)) :
    (((interchange f).hom.app A).val.app (op (f ⁻¹ᵁ U))).hom
      (localPullback f _ U (up Y A U s)) = up X _ (f ⁻¹ᵁ U) (prePull f A U s) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app ((moduleAdjunction Y).comp (sa f))
    ((pa f).comp (moduleAdjunction X)) A
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
  exact congrArg (fun a ↦ a.app' (op U) s) h

private lemma pullIso_apply (M : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) :
    (((pullIso f).hom.app M).val.app (op (f ⁻¹ᵁ U))).hom (localPullback f M U s) =
      up X _ (f ⁻¹ᵁ U) (prePull f M.val U s) := by
  let adj := SheafOfModules.PullbackConstruction.adjunction f.toRingCatSheafHom
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (sa f) adj M
  rw [← adj.homEquiv_id] at h
  change _ = ((SheafOfModules.fullyFaithfulForget _).homEquiv.symm
    ((pa f).homEquiv _ _ ((moduleAdjunction X).homEquiv _ _ (𝟙 _)))) at h
  rw [Adjunction.homEquiv_id] at h
  exact congrArg (fun a ↦ (a.val.app (op U)).hom s) h

private lemma delta_pure (A B : ModulePresheaves Y) (U : Y.Opens) (s : A.obj (op U))
    (t : B.obj (op U)) :
    (Functor.OplaxMonoidal.δ (pb f) A B).app' (op (f ⁻¹ᵁ U))
      (prePull f (A ⊗ B) U (s ⊗ₜ[Γ(Y, U)] t)) =
        prePull f A U s ⊗ₜ[Γ(X, f ⁻¹ᵁ U)] prePull f B U t := by
  have h := ((pa f).homEquiv _ _).apply_symm_apply
    (((pa f).unit.app A ⊗ₘ (pa f).unit.app B) ≫ Functor.LaxMonoidal.μ (pf f) _ _)
  exact (congrArg (fun a ↦ a.app' (op U) (s ⊗ₜ[Γ(Y, U)] t)) h).trans
    (PresheafOfModules.PullbackMonoidal.pf_μ_app_tmul _ f.c _ _ U _ _)

private def comparison (M N : Y.Modules) :
    (Scheme.Modules.pullback f).obj (moduleTensor Y M N) ≅
      moduleTensor X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) :=
  (interchange f).app (M.val ⊗ N.val) ≪≫
    (sheafifyModules X).mapIso (Functor.Monoidal.μIso (pb f) M.val N.val).symm ≪≫
    asIso (pairComparison X ((pb f).obj M.val) ((pb f).obj N.val)) ≪≫
    NativeTensorComparisons.tensorIso ((pullIso f).symm.app M) ((pullIso f).symm.app N)

private abbrev pbEv {Z : Scheme.{0}} {A B : Z.Modules} (k : A ⟶ B) (U : Z.Opens)
    (s : Γ(A, U)) := (k.val.app (op U)).hom s

private lemma pullIso_inv_apply (M : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) :
    pbEv ((pullIso f).inv.app M) (f ⁻¹ᵁ U) (up X _ (f ⁻¹ᵁ U) (prePull f M.val U s)) =
      localPullback f M U s := by
  rw [← pullIso_apply]
  change pbEv (((pullIso f).hom.app M) ≫ ((pullIso f).inv.app M)) _ _ = _
  rw [Iso.hom_inv_id_app]
  rfl

private lemma compare_pure (M N : Y.Modules) (U : Y.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    pbEv (comparison f M N).hom (f ⁻¹ᵁ U) (localPullback f _ U (localTensor M N U s t)) =
      localTensor _ _ _ (localPullback f M U s) (localPullback f N U t) := by
  let V := f ⁻¹ᵁ U
  let a := (pb f).obj M.val
  let b := (pb f).obj N.val
  let q := (pullIso f).inv
  change pbEv (tensorMap (q.app M) (q.app N)) V (pbEv (pairComparison X a b) V
    (pbEv ((sheafifyModules X).map (Functor.OplaxMonoidal.δ (pb f) M.val N.val)) V
      (pbEv ((interchange f).hom.app _) V (localPullback f _ U (up Y _ U (s ⊗ₜ[Γ(Y, U)] t)))))) = _
  rw [show pbEv ((interchange f).hom.app _) V _ = _ from
    interchange_apply f (M.val ⊗ N.val) U (s ⊗ₜ[Γ(Y, U)] t)]
  rw [show pbEv ((sheafifyModules X).map _) V _ = _ from unit_naturality_apply X
    (Functor.OplaxMonoidal.δ (pb f) M.val N.val) (op V) (prePull f _ U (s ⊗ₜ[Γ(Y, U)] t))]
  rw [delta_pure]
  rw [show pbEv (pairComparison X a b) V _ = _ from pairComparison_apply_tmul X a b (op V) _ _]
  rw [show pbEv (tensorMap (q.app M) (q.app N)) V _ = _ from
    SheafTensorSections.tensorMap_tensorSection X _ _ V (q.app M) (q.app N) _ _]
  exact congrArg₂ (localTensor _ _ V) (pullIso_inv_apply f M U s) (pullIso_inv_apply f N U t)

private lemma pull_map {M N : Y.Modules} (a : M ⟶ N) (U : Y.Opens) (s : Γ(M, U)) :
    pbEv ((Scheme.Modules.pullback f).map a) (f ⁻¹ᵁ U) (localPullback f M U s) =
      localPullback f N U (pbEv a U s) :=
  (congrArg (fun b ↦ pbEv b U s) ((sa f).unit.naturality a)).symm

private lemma pulled_tensor_ext {M N : Y.Modules} {G : X.Modules}
    {a b : (Scheme.Modules.pullback f).obj (moduleTensor Y M N) ⟶ G}
    (h : ∀ U (s : Γ(M, U)) (t : Γ(N, U)),
      pbEv a (f ⁻¹ᵁ U) (localPullback f _ U (localTensor M N U s t)) =
        pbEv b (f ⁻¹ᵁ U) (localPullback f _ U (localTensor M N U s t))) : a = b := by
  apply ((sa f).homEquiv _ _).injective
  exact SheafTensorSections.tensor_hom_ext Y M N h

private lemma tensor_map_pure {Z : Scheme.{0}} {M M' N N' : Z.Modules} (a : M ⟶ M') (b : N ⟶ N')
    (U : Z.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    pbEv (tensorMap a b) U (localTensor M N U s t) = localTensor M' N' U (pbEv a U s) (pbEv b U t) :=
  SheafTensorSections.tensorMap_tensorSection Z M N U a b s t

/-- The tensor comparison for inverse image of sheaves of modules, characterized by sending every
pulled-back local pure tensor to the tensor of the pulled-back sections on each smaller open.

Sources: Stacks Project, Tags 01CY and 01CR. -/
public def nativePullbackTensor : PullbackTensorData f where
  comparison := comparison f
  naturality {M M' N N'} a b := by
    apply pulled_tensor_ext
    intro U s t
    change pbEv (comparison f M' N').hom _ (pbEv ((Scheme.Modules.pullback f).map (tensorMap a b)) _ _) =
      pbEv (tensorMap _ _) _ (pbEv (comparison f M N).hom _ _)
    rw [pull_map, tensor_map_pure, compare_pure, compare_pure, tensor_map_pure, pull_map, pull_map]
  local_normalization M N U V h s t := by
    let i := (homOfLE h).op
    have hn := PresheafOfModules.naturality_apply (comparison f M N).hom.val i
      (localPullback f _ U (localTensor M N U s t))
    refine hn.trans ?_
    rw [show pbEv (comparison f M N).hom (f ⁻¹ᵁ U) _ = _ from compare_pure f M N U s t]
    exact SheafTensorSections.tensorSection_restriction X _ _ _ V h _ _

end MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
