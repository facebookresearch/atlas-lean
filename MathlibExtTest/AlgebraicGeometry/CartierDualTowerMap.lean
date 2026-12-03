/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CartierDualTowerMap

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry PDivisibleGroupSchemes PDivisibleCartierTowerModels
open MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat
open MathlibExt.AlgebraicGeometry.PDivisibleCartierGroupMaps
open scoped CategoryTheory.MonObj

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {G : PDivisibleGroup (Spec (.of R)) p} (DG : CartierDualTower p R G)

example {H : PDivisibleGroup (Spec (.of R)) p} (f : PDivisibleGroupMaps.Hom p G H)
    (DH : CartierDualTower p R H) (n : ℕ) :
    finiteMap p R (cartierDualTowerMap p R G H f DG DH).hom n =
      (DH.finiteIso n).hom ≫ finiteDualMap p R f n ≫ (DG.finiteIso n).inv := by
  have h := (cartierDualTowerMap p R G H f DG DH).finite n
  simpa using congrArg (fun a => a ≫ (DG.finiteIso n).inv) h

private noncomputable def identTowerMap : PDivisibleGroupMaps.Hom p G G :=
  ⟨𝟙 G.levels, fun n => by change IsMonHom (𝟙 (G.levels.obj n)); infer_instance⟩

private theorem identityComponent (d : DualHom p R (identTowerMap (p := p) (G := G)) DG DG) (n : ℕ) :
    d.hom.levels.app n = 𝟙 (DG.group.levels.obj n) := by
  let f := identTowerMap (p := p) (G := G)
  have h₁ : finiteMap p R f n = 𝟙 (finiteLevel p R G n) := by rfl
  have h₂ : finiteDualMap p R f n = 𝟙 (dualLevel p R G n) := by
    unfold finiteDualMap
    rw [h₁]
    exact (cartierDualFunctor R).map_id _
  have h₃ : finiteMap p R d.hom n = 𝟙 (finiteLevel p R DG.group n) := by
    apply (cancel_mono (DG.finiteIso n).hom).1
    have hs : finiteMap p R d.hom n ≫ (DG.finiteIso n).hom =
        (DG.finiteIso n).hom ≫ finiteDualMap p R f n := d.finite n
    simpa only [h₂, Category.comp_id, Category.id_comp] using hs
  exact congrArg (fun a : finiteLevel p R DG.group n ⟶ finiteLevel p R DG.group n =>
    a.hom.hom.hom.hom) h₃

example (n : ℕ) :
    (cartierDualTowerMap p R G G identTowerMap DG DG).hom.levels.app n = 𝟙 _ :=
  identityComponent DG _ n
