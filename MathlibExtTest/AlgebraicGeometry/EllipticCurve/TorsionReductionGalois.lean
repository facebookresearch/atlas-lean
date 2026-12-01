/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionReductionGalois

open WeierstrassCurve WeierstrassCurve.Affine MathlibExt.Algebra.Module.Torsion

#check @WeierstrassCurve.IsGoodModel.isElliptic
#check @WeierstrassCurve.IsGoodModel.isElliptic_of_model_map_eq
#check @WeierstrassCurve.IsGoodModel.reducePoint_map
#check @WeierstrassCurve.IsGoodModel.reduceTorsion_bijective
#check @WeierstrassCurve.IsGoodModel.reduceTorsionEquiv
#check @WeierstrassCurve.IsGoodModel.coe_reduceTorsionEquiv
#check @WeierstrassCurve.IsGoodModel.reduceTateModule
#check @WeierstrassCurve.IsGoodModel.coe_levelProj_reduceTateModule
#check @WeierstrassCurve.IsGoodModel.reduceTateModule_map
#check @MathlibExt.Algebra.Module.Torsion.TateModule.linearEquivOfLevels
#check @MathlibExt.Algebra.Module.Torsion.TateModule.levelProj_linearEquivOfLevels

-- Over algebraically closed fields, every `n`-torsion point of the reduced curve, `n` a unit of
-- `O`, is the reduction of an `n`-torsion point.
example {F K k L : Type*} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra k L]
    [IsAlgClosed K] [IsAlgClosed L] [DecidableEq K] [DecidableEq L] {O : ValuationSubring K}
    {W : WeierstrassCurve F} (hW : W.IsGoodModel O) {Er : WeierstrassCurve k} {ρ : O →+* L}
    (hρ : hW.model.toAffine.map ρ = Er⁄L) {n : ℕ} (hn : (n : K) ∉ O.nonunits)
    (Q : Submodule.torsionBy ℤ (Er⁄L).Point n) :
    ∃ P : Submodule.torsionBy ℤ (W⁄K).Point n, hW.reducePoint hρ P = Q := by
  obtain ⟨P, hP⟩ := (IsGoodModel.reduceTorsion_bijective hρ hn).2 Q
  exact ⟨P, (IsGoodModel.coe_reduceTorsion hρ hn P).symm.trans (congrArg Subtype.val hP)⟩

-- The identities of `K` and `L` satisfy the hypotheses of the equivariance statement.
example {F K k L : Type*} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra k L]
    [DecidableEq K] [DecidableEq L] {O : ValuationSubring K} {W : WeierstrassCurve F}
    (hW : W.IsGoodModel O) {Er : WeierstrassCurve k} {ρ : O →+* L}
    (hρ : hW.model.toAffine.map ρ = Er⁄L) (P : (W⁄K).Point) :
    hW.reducePoint hρ (Point.map (W' := W) (AlgHom.id F K) P) =
      Point.map (W' := Er) (AlgHom.id k L) (hW.reducePoint hρ P) :=
  IsGoodModel.reducePoint_map hρ (AlgHom.id F K) (by ext; rfl) (AlgHom.id k L)
    (fun _ _ ↦ rfl) P

-- On Tate modules, reduction is reduction on each torsion level.
example {F K k L : Type*} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra k L]
    [IsAlgClosed K] [IsAlgClosed L] [DecidableEq K] [DecidableEq L] {O : ValuationSubring K}
    {W : WeierstrassCurve F} (hW : W.IsGoodModel O) {Er : WeierstrassCurve k} {ρ : O →+* L}
    (hρ : hW.model.toAffine.map ρ = Er⁄L) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : K) ∉ O.nonunits)
    (x : TateModule ℓ (W⁄K).Point) (m : ℕ) :
    (TateModule.levelProj m (IsGoodModel.reduceTateModule hρ hℓ x) : (Er⁄L).Point) =
      hW.reducePoint hρ (TateModule.levelProj m x : (W⁄K).Point) :=
  IsGoodModel.coe_levelProj_reduceTateModule hρ hℓ x m

-- The identity isomorphisms of the torsion levels give the identity of the Tate module.
example {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] (x : TateModule p A) :
    TateModule.linearEquivOfLevels (fun n ↦ AddEquiv.refl (TateModuleLevel p A n))
      (fun _ _ ↦ rfl) x = x :=
  TateModule.ext_levelProj fun n ↦ TateModule.levelProj_linearEquivOfLevels _ _ x n
