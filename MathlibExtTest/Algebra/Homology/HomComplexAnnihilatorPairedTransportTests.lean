/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua, Codex
module

import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexReducedNaturality
import Mathlib.Algebra.Homology.Single
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Paired source and target transport of an annihilator cochain

All four complexes are supported in degree zero. The source maps η and η′
are multiplication by seven on the integers. The target maps ε and ε′
are reduction from `ZMod 14` to `ZMod 2`. The cochain τ sends one to two,
so it annihilates both outer maps.

The source square uses multiplication by two on both integer objects;
the target square uses multiplication by three on `ZMod 14` and identity
on `ZMod 2`. Their joint transport sends one to twelve modulo fourteen.
Reconstruction after transport of the annihilator and reconstruction after
transport of its cokernel–kernel factor give this same value. Transporting
only the source or only the target gives four or six, respectively.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex

namespace MathlibExtTest.HomComplexAnnihilatorPairedTransport

private abbrev D := AddCommGrpCat.{0}
private abbrev Z : D := AddCommGrpCat.of ℤ
private abbrev Z14 : D := AddCommGrpCat.of (ZMod 14)
private abbrev Z2 : D := AddCommGrpCat.of (ZMod 2)
private abbrev single : D ⥤ CochainComplex D ℤ :=
  HomologicalComplex.single D (.up ℤ) (0 : ℤ)

private abbrev KZ := single.obj Z
private abbrev K14 := single.obj Z14
private abbrev K2 := single.obj Z2
private abbrev sourceCoordinate : KZ.X 0 ≅ Z :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z
private abbrev targetCoordinate : K14.X 0 ≅ Z14 :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 Z14

private abbrev intScalar (n : ℤ) : Z ⟶ Z :=
  AddCommGrpCat.ofHom (n • AddMonoidHom.id ℤ)
private abbrev residueScalar (n : ℤ) : Z14 ⟶ Z14 :=
  AddCommGrpCat.ofHom (n • AddMonoidHom.id (ZMod 14))
private abbrev reduction : Z14 ⟶ Z2 :=
  AddCommGrpCat.ofHom (ZMod.castHom (by decide : 2 ∣ 14) (ZMod 2)).toAddMonoidHom
private abbrev doubleReduction : Z ⟶ Z14 :=
  AddCommGrpCat.ofHom ((2 : ℤ) • Int.castAddHom (ZMod 14))

private abbrev eta : KZ ⟶ KZ := single.map (intScalar 7)
private abbrev epsilon : K14 ⟶ K2 := single.map reduction
private abbrev tauHom : KZ ⟶ K14 := single.map doubleReduction
private abbrev sourceChange : KZ ⟶ KZ := single.map (intScalar 2)
private abbrev targetChange : K14 ⟶ K14 := single.map (residueScalar 3)
private abbrev targetQuotientChange : K2 ⟶ K2 := 𝟙 K2
private abbrev tau : Cochain KZ K14 0 := Cochain.ofHom tauHom

private theorem source_group_square :
    intScalar 7 ≫ intScalar 2 = intScalar 2 ≫ intScalar 7 := by
  apply AddCommGrpCat.ext
  intro n
  change (2 : ℤ) • ((7 : ℤ) • n) = (7 : ℤ) • ((2 : ℤ) • n)
  simp only [smul_smul]
  exact congrArg (fun r : ℤ => r • n) (mul_comm (2 : ℤ) (7 : ℤ))

private theorem source_square : eta ≫ sourceChange = sourceChange ≫ eta :=
  (single.map_comp (intScalar 7) (intScalar 2)).symm.trans
    ((congrArg single.map source_group_square).trans
      (single.map_comp (intScalar 2) (intScalar 7)))

private theorem target_group_square : reduction = residueScalar 3 ≫ reduction := by
  apply AddCommGrpCat.ext
  intro x
  exact (by decide : ∀ x : ZMod 14,
    (ZMod.castHom (by decide : 2 ∣ 14) (ZMod 2)) x =
      (ZMod.castHom (by decide : 2 ∣ 14) (ZMod 2)) ((3 : ℤ) • x)) x

private theorem target_square :
    epsilon ≫ targetQuotientChange = targetChange ≫ epsilon :=
  (Category.comp_id epsilon).trans
    ((congrArg single.map target_group_square).trans
      (single.map_comp (residueScalar 3) reduction))

private theorem sourceChange_ne_identity : sourceChange ≠ 𝟙 KZ := by
  intro h
  have hm : single.map (intScalar 2) = single.map (𝟙 Z) :=
    h.trans (single.map_id Z).symm
  have hg : intScalar 2 = 𝟙 Z := single.map_injective hm
  have hv := ConcreteCategory.congr_hom hg (1 : ℤ)
  change (2 : ℤ) = 1 at hv
  norm_num at hv

private theorem targetChange_ne_identity : targetChange ≠ 𝟙 K14 := by
  intro h
  have hm : single.map (residueScalar 3) = single.map (𝟙 Z14) :=
    h.trans (single.map_id Z14).symm
  have hg : residueScalar 3 = 𝟙 Z14 := single.map_injective hm
  have hv := ConcreteCategory.congr_hom hg (1 : ZMod 14)
  change (3 : ZMod 14) = 1 at hv
  exact (by decide : (3 : ZMod 14) ≠ 1) hv

private theorem source_annihilation_group : intScalar 7 ≫ doubleReduction = 0 := by
  apply AddCommGrpCat.ext
  intro n
  change ((2 : ℤ) • Int.castAddHom (ZMod 14)) ((7 : ℤ) • n) = 0
  rw [map_zsmul]
  change (7 : ℤ) • ((2 : ℤ) • (n : ZMod 14)) = 0
  rw [smul_smul]
  exact (by decide : ∀ x : ZMod 14, (14 : ℤ) • x = 0) (n : ZMod 14)

private theorem target_annihilation_group : doubleReduction ≫ reduction = 0 := by
  apply AddCommGrpCat.ext
  intro n
  change reduction.hom ((2 : ℤ) • (n : ZMod 14)) = 0
  rw [map_zsmul]
  exact (by decide : ∀ x : ZMod 2, (2 : ℤ) • x = 0) (reduction.hom (n : ZMod 14))

private theorem eta_tau : eta ≫ tauHom = 0 :=
  (single.map_comp (intScalar 7) doubleReduction).symm.trans
    ((congrArg single.map source_annihilation_group).trans (single.map_zero Z Z14))

private theorem tau_epsilon : tauHom ≫ epsilon = 0 :=
  (single.map_comp doubleReduction reduction).symm.trans
    ((congrArg single.map target_annihilation_group).trans (single.map_zero Z Z2))

private def tauAnn : Cochain.annihilator eta epsilon 0 :=
  ⟨tau, (Cochain.mem_annihilator eta epsilon 0 tau).mpr ⟨by
    rw [tau, ← Cochain.ofHom_comp, eta_tau, Cochain.ofHom_zero], by
    rw [tau, ← Cochain.ofHom_comp, tau_epsilon, Cochain.ofHom_zero]⟩⟩

private abbrev transported : Cochain.annihilator eta epsilon 0 :=
  Cochain.annihilatorMap eta epsilon eta epsilon sourceChange sourceChange
    targetChange targetQuotientChange source_square target_square 0 tauAnn

private def value (sigma : Cochain KZ K14 0) : ZMod 14 :=
  targetCoordinate.hom (sigma.v 0 0 rfl (sourceCoordinate.inv (1 : ℤ)))

private theorem value_single_map (f : Z ⟶ Z14) :
    value (Cochain.ofHom (single.map f)) = f (1 : ℤ) := by
  have h := (HomologicalComplex.singleCompEvalIsoSelf D (.up ℤ) (0 : ℤ)).hom.naturality f
  change (single.map f).f 0 ≫ targetCoordinate.hom = sourceCoordinate.hom ≫ f at h
  have hv := ConcreteCategory.congr_hom h (sourceCoordinate.inv (1 : ℤ))
  change value (Cochain.ofHom (single.map f)) =
    f (sourceCoordinate.hom (sourceCoordinate.inv (1 : ℤ))) at hv
  rw [show sourceCoordinate.hom (sourceCoordinate.inv (1 : ℤ)) = (1 : ℤ) from
    ConcreteCategory.congr_hom sourceCoordinate.inv_hom_id (1 : ℤ)] at hv
  exact hv

private theorem transported_cochain :
    transported.val =
      Cochain.ofHom (single.map ((intScalar 2 ≫ doubleReduction) ≫ residueScalar 3)) := by
  refine (Cochain.annihilatorMap_apply eta epsilon eta epsilon sourceChange sourceChange
    targetChange targetQuotientChange source_square target_square 0 tauAnn).trans ?_
  change (((Cochain.ofHom sourceChange).comp (Cochain.ofHom tauHom) (zero_add 0)).comp
    (Cochain.ofHom targetChange) (add_zero 0)) = _
  rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp]
  exact congrArg Cochain.ofHom
    ((congrArg (fun f => f ≫ single.map (residueScalar 3))
      (single.map_comp (intScalar 2) doubleReduction).symm).trans
        (single.map_comp (intScalar 2 ≫ doubleReduction) (residueScalar 3)).symm)

private theorem transported_value : value transported.val = (12 : ZMod 14) :=
  (congrArg value transported_cochain).trans
    ((value_single_map ((intScalar 2 ≫ doubleReduction) ≫ residueScalar 3)).trans
      (by decide : (3 : ℤ) • ((2 : ℤ) • (2 : ZMod 14)) = (12 : ZMod 14)))

local instance : HasCokernel eta := HomologicalComplex.hasCokernel_of_hasCokernel_f eta
local instance : HasKernel epsilon := HomologicalComplex.hasKernel_of_hasKernel_f epsilon

private abbrev comparison := Cochain.cokernelKernelHomComplexIso eta epsilon
private abbrev quotientMap := cokernel.map eta eta sourceChange sourceChange source_square
private abbrev kernelMap :=
  kernel.map epsilon epsilon targetChange targetQuotientChange target_square

private def originalFactor : Cochain (cokernel eta) (kernel epsilon) 0 :=
  (comparison.inv.f 0) tauAnn
private def transportedFactor : Cochain (cokernel eta) (kernel epsilon) 0 :=
  ((CochainComplex.HomComplex.mapOfHom quotientMap kernelMap).f 0) originalFactor
private def factorOfTransport : Cochain (cokernel eta) (kernel epsilon) 0 :=
  (comparison.inv.f 0) transported

private def reconstruction (theta : Cochain (cokernel eta) (kernel epsilon) 0) :
    Cochain KZ K14 0 :=
  ((Cochain.ofHom (cokernel.π eta)).comp theta (zero_add 0)).comp
    (Cochain.ofHom (kernel.ι epsilon)) (add_zero 0)

private theorem reconstruction_forward (theta : Cochain (cokernel eta) (kernel epsilon) 0) :
    reconstruction theta = ((comparison.hom.f 0) theta : Cochain.annihilator eta epsilon 0).val :=
  (Cochain.cokernelKernelHomComplexIso_hom_f_apply eta epsilon 0 theta).symm

private theorem forward_inverse (sigma : Cochain.annihilator eta epsilon 0) :
    (comparison.hom.f 0) ((comparison.inv.f 0) sigma) = sigma := by
  have h := congrArg (fun f : Cochain.annihilatorComplex eta epsilon ⟶
    Cochain.annihilatorComplex eta epsilon => f.f 0) comparison.inv_hom_id
  have hv := ConcreteCategory.congr_hom h sigma
  change (comparison.hom.f 0) ((comparison.inv.f 0) sigma) = sigma at hv
  exact hv

private theorem forward_transport :
    (comparison.hom.f 0) transportedFactor = transported := by
  have h := Cochain.cokernelKernelHomComplexIso_hom_naturality eta epsilon eta epsilon
    sourceChange sourceChange targetChange targetQuotientChange source_square target_square
  have h0 := congrArg (fun f => f.f 0) h
  have hv := ConcreteCategory.congr_hom h0 originalFactor
  change (comparison.hom.f 0) transportedFactor =
    Cochain.annihilatorMap eta epsilon eta epsilon sourceChange sourceChange
      targetChange targetQuotientChange source_square target_square 0
        ((comparison.hom.f 0) originalFactor) at hv
  rw [show (comparison.hom.f 0) originalFactor = tauAnn from forward_inverse tauAnn] at hv
  exact hv

private theorem reconstruction_via_squares : value (reconstruction transportedFactor) = 12 := by
  rw [reconstruction_forward, forward_transport]
  exact transported_value

private theorem reconstruction_via_annihilator : value (reconstruction factorOfTransport) = 12 := by
  rw [reconstruction_forward, show (comparison.hom.f 0) factorOfTransport = transported from
    forward_inverse transported]
  exact transported_value

private def sourceOnlyValue : ZMod 14 :=
  value (Cochain.ofHom (single.map (intScalar 2 ≫ doubleReduction)))
private def targetOnlyValue : ZMod 14 :=
  value (Cochain.ofHom (single.map (doubleReduction ≫ residueScalar 3)))

private theorem sourceOnly_value : sourceOnlyValue = 4 :=
  (value_single_map (intScalar 2 ≫ doubleReduction)).trans
    (by decide : (2 : ℤ) • (2 : ZMod 14) = (4 : ZMod 14))

private theorem targetOnly_value : targetOnlyValue = 6 :=
  (value_single_map (doubleReduction ≫ residueScalar 3)).trans
    (by decide : (3 : ℤ) • (2 : ZMod 14) = (6 : ZMod 14))

example : eta ≫ sourceChange = sourceChange ≫ eta := source_square

example : epsilon ≫ targetQuotientChange = targetChange ≫ epsilon := target_square

example : sourceChange ≠ 𝟙 KZ := sourceChange_ne_identity

example : targetChange ≠ 𝟙 K14 := targetChange_ne_identity

example : value tau = (2 : ZMod 14) :=
  (value_single_map doubleReduction).trans
    (by decide : (2 : ℤ) • (1 : ZMod 14) = (2 : ZMod 14))

example : value transported.val = (12 : ZMod 14) := transported_value

example : value (reconstruction transportedFactor) = (12 : ZMod 14) := reconstruction_via_squares

example : value (reconstruction factorOfTransport) = (12 : ZMod 14) :=
  reconstruction_via_annihilator

example : value (reconstruction transportedFactor) = value (reconstruction factorOfTransport) :=
  reconstruction_via_squares.trans reconstruction_via_annihilator.symm

example : value (reconstruction transportedFactor) ≠ sourceOnlyValue := by
  rw [reconstruction_via_squares, sourceOnly_value]
  exact (by decide : (12 : ZMod 14) ≠ 4)

example : value (reconstruction transportedFactor) ≠ targetOnlyValue := by
  rw [reconstruction_via_squares, targetOnly_value]
  exact (by decide : (12 : ZMod 14) ≠ 6)

end MathlibExtTest.HomComplexAnnihilatorPairedTransport
