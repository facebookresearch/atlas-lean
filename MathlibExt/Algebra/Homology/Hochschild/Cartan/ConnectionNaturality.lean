/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientCurvature

/-!
# Naturality of earned connection brackets and curvature

Intertwining the actual coefficient connection maps intertwines
their computed commutator. Intertwining the selected bracket map
also intertwines curvature. With the genuine algebra/action
compatibility, the native coefficient chain maps transport the
actual curvature chain endomorphisms and their normalized versions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v v' w w' z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection

section IndependentHeights

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

/-- Intertwining connection maps intertwines their actual earned bracket map. -/
theorem bracket_naturality (f : M →ₗ[k] N)
    (DA EA : Derivation k A A) (DB EB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (eA : CoefficientConnection k A M EA)
    (cB : CoefficientConnection k B N DB) (eB : CoefficientConnection k B N EB)
    (hc : ∀ m, f (cA.map m) = cB.map (f m))
    (he : ∀ m, f (eA.map m) = eB.map (f m)) :
    f.comp (bracket k A M DA EA cA eA).map =
      (bracket k B N DB EB cB eB).map.comp f := by
  ext m
  simp only [bracket_map, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, hc, he]

/-- Intertwining the actual maps and the selected bracket connection intertwines the earned curvature. -/
theorem curvature_naturality (f : M →ₗ[k] N)
    (DA EA : Derivation k A A) (DB EB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (eA : CoefficientConnection k A M EA)
    (cB : CoefficientConnection k B N DB) (eB : CoefficientConnection k B N EB)
    (rA : CoefficientConnection k A M ⁅DA, EA⁆) (rB : CoefficientConnection k B N ⁅DB, EB⁆)
    (hc : ∀ m, f (cA.map m) = cB.map (f m))
    (he : ∀ m, f (eA.map m) = eB.map (f m))
    (hr : ∀ m, f (rA.map m) = rB.map (f m)) :
    f.comp ((curvature k A M DA EA cA eA rA).restrictScalars k) =
      ((curvature k B N DB EB cB eB rB).restrictScalars k).comp f := by
  ext m
  simp only [curvature_restrictScalars, LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
    hc, he, hr]

end IndependentHeights

section CommonCoefficientHeight

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M N : Type (max u v v' z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

/-- A genuine compatible coefficient map intertwines the actual curvature chain actions. -/
@[reassoc]
theorem curvature_chainMap_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA EA : Derivation k A A) (DB EB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (eA : CoefficientConnection k A M EA)
    (cB : CoefficientConnection k B N DB) (eB : CoefficientConnection k B N EB)
    (rA : CoefficientConnection k A M ⁅DA, EA⁆) (rB : CoefficientConnection k B N ⁅DB, EB⁆)
    (hc : ∀ m, f (cA.map m) = cB.map (f m))
    (he : ∀ m, f (eA.map m) = eB.map (f m))
    (hr : ∀ m, f (rA.map m) = rB.map (f m)) :
    CoefficientLie.endChainMap k A M (curvature k A M DA EA cA eA rA) ≫
        Symmetric.coefficientChainMap.{u, v, v', z} g f hf =
      Symmetric.coefficientChainMap.{u, v, v', z} g f hf ≫
        CoefficientLie.endChainMap k B N (curvature k B N DB EB cB eB rB) :=
  CoefficientLie.chainMap_naturality g f hf 0 0
    (CoefficientLie.zeroConnection k A M (curvature k A M DA EA cA eA rA))
    (CoefficientLie.zeroConnection k B N (curvature k B N DB EB cB eB rB))
    (fun _ => by simp) (fun m => DFunLike.congr_fun
      (curvature_naturality f DA EA DB EB cA eA cB eB rA rB hc he hr) m)

/-- The same earned curvature naturality holds for the actual normalized coefficient chain maps. -/
@[reassoc]
theorem curvature_normalizedChainMap_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA EA : Derivation k A A) (DB EB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (eA : CoefficientConnection k A M EA)
    (cB : CoefficientConnection k B N DB) (eB : CoefficientConnection k B N EB)
    (rA : CoefficientConnection k A M ⁅DA, EA⁆) (rB : CoefficientConnection k B N ⁅DB, EB⁆)
    (hc : ∀ m, f (cA.map m) = cB.map (f m))
    (he : ∀ m, f (eA.map m) = eB.map (f m))
    (hr : ∀ m, f (rA.map m) = rB.map (f m)) :
    CoefficientLie.normalizedEndChainMap k A M (curvature k A M DA EA cA eA rA) ≫
        Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf =
      Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf ≫
        CoefficientLie.normalizedEndChainMap k B N (curvature k B N DB EB cB eB rB) :=
  CoefficientLie.normalizedChainMap_naturality g f hf 0 0
    (CoefficientLie.zeroConnection k A M (curvature k A M DA EA cA eA rA))
    (CoefficientLie.zeroConnection k B N (curvature k B N DB EB cB eB rB))
    (fun _ => by simp) (fun m => DFunLike.congr_fun
      (curvature_naturality f DA EA DB EB cA eA cB eB rA rB hc he hr) m)

end CommonCoefficientHeight

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection
