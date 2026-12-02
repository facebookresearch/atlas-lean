/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The map on completed fibres induced by an isomorphism of module sheaves

Yuan–Zhang, *Adelic line bundles on quasi-projective varieties*, arXiv:2105.13587v9,
§3.2.2, identifies the analytic line fibre with the algebraic fibre extended to the
completed residue field; see §A.5.1 for the local-field metric setting. The stalk formula
for pullback of modules (Stacks Project, Tag 0098) applies without a rank assumption.
Here the scalar map is the residue map followed by completion; no metric is transported.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev ModStalk {Y : Scheme.{0}} (L : Y.Modules) (x : Y) :=
  TopCat.Presheaf.stalk L.val.presheaf x

private abbrev stalkMapAdd {Y : Scheme.{0}} {L M : Y.Modules} (f : L ⟶ M) (x : Y) :
    ModStalk L x →+ ModStalk M x :=
  ((TopCat.Presheaf.stalkFunctor Ab x).map f.mapPresheaf).hom

private theorem stalkMap_smul {Y : Scheme.{0}} {L M : Y.Modules} (f : L ⟶ M) (x : Y)
    (r : Y.presheaf.stalk x) (m : ModStalk L x) :
    stalkMapAdd f x (r • m) = r • stalkMapAdd f x m := by
  obtain ⟨U, hx, a, rfl⟩ := Y.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hxV, s, rfl⟩ := L.presheaf.exists_le_germ_eq m hx
  let i : V ⟶ U := homOfLE hVU
  let b := Y.presheaf.map i.op a
  rw [← Y.presheaf.germ_res_apply i x hxV a]
  calc
    _ = stalkMapAdd f x (L.presheaf.germ V x hxV (b • s)) :=
      congrArg (stalkMapAdd f x) (PresheafOfModules.germ_smul L.val x V hxV b s).symm
    _ = M.presheaf.germ V x hxV (f.app V (b • s)) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV f.mapPresheaf _
    _ = M.presheaf.germ V x hxV (b • f.app V s) := congrArg _ (f.app_smul b s)
    _ = _ := (PresheafOfModules.germ_smul (R := Y.presheaf) M.val x V hxV b (f.app V s)).trans
      (congrArg (fun z : ModStalk M x ↦ Y.presheaf.germ V x hxV b • z)
        (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV f.mapPresheaf s).symm)

private def stalkEquiv {Y : Scheme.{0}} {L M : Y.Modules} (e : L ≅ M) (x : Y) :
    ModStalk L x ≃ₗ[Y.presheaf.stalk x] ModStalk M x :=
  let E := (Scheme.Modules.toPresheaf Y ⋙ TopCat.Presheaf.stalkFunctor Ab x).mapIso e
  { E.addCommGroupIsoToAddEquiv with map_smul' := stalkMap_smul e.hom x }

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

variable (K : Type) [NormedField K] (X : Over (Spec (.of K))) (L M : X.left.Modules)

/-- The completed-fibre equivalence of a module-sheaf isomorphism. It sends the value of
any local section to the value of its image on the same open set. -/
public def lineFibreIso (e : L ≅ M) : FibreIso K X L M e where
  map p := LinearEquiv.baseChange (X.left.presheaf.stalk p.schemePoint) (CompletedResidue K X p)
    (moduleStalk K X L p) (moduleStalk K X M p) (stalkEquiv e p.schemePoint)
  section_normalized U s p hp := by
    unfold evaluateSection
    rw [LinearEquiv.baseChange_tmul]
    exact congrArg (fun z : ModStalk M p.schemePoint ↦
      (1 : CompletedResidue K X p) ⊗ₜ[X.left.presheaf.stalk p.schemePoint] z)
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U p.schemePoint hp e.hom.mapPresheaf s)

end WantedExt.AlgebraicGeometry.MetrizedLineOperations

namespace MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L M : X.left.Modules}

-- Every stalk element is a germ, and tensors with left factor one generate over H(x).
public instance (e : L ≅ M) : Subsingleton (FibreIso K X L M e) where
  allEq F G := by
    suffices h : F.map = G.map by cases F; cases G; congr
    funext p
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.AlgebraTensorModule.ext
    intro a m
    obtain ⟨U, hp, s, rfl⟩ := L.presheaf.exists_germ_eq m
    have h := (F.section_normalized U s p hp).trans (G.section_normalized U s p hp).symm
    have tensor_eq : a • evaluateSection K X L s p hp =
        a ⊗ₜ[X.left.presheaf.stalk p.schemePoint]
          TopCat.Presheaf.germ L.val.presheaf U p.schemePoint hp s := by
      rw [evaluateSection, TensorProduct.smul_tmul']
      simp
    calc
      _ = F.map p (a • evaluateSection K X L s p hp) := congrArg (F.map p) tensor_eq.symm
      _ = a • F.map p (evaluateSection K X L s p hp) := (F.map p).map_smul a _
      _ = a • G.map p (evaluateSection K X L s p hp) := congrArg (a • ·) h
      _ = G.map p (a • evaluateSection K X L s p hp) := ((G.map p).map_smul a _).symm
      _ = _ := congrArg (G.map p) tensor_eq

end MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
