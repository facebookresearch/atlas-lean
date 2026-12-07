/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectionNaturality

/-!
# Coefficient Lie naturality at independent universe heights

An actual coefficient connection lifts along ULift by lifting its
coefficient map and its module Leibniz proof. The existing native
coefficientChainMapAt and normalizedCoefficientMapAt then supply
categorical naturality for independently sized algebras and coefficient
modules. Their common lift height is explicit; the original module
and connection data are retained in every tensor coordinate.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v v' w w' z l

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

attribute [local instance] ModuleCat.Algebra.Hochschild.uliftSMulCommClass

section Lift

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The actual coefficient connection lifts with its module Leibniz law, at any selected height. -/
def liftConnection (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientConnection k A (ULift.{l} M) D where
  map := (ModuleCat.Algebra.Hochschild.liftLinearMap c.map : ULift.{l} M →ₗ[k] ULift.{l} M)
  leibniz a m := by
    apply ULift.ext
    exact c.leibniz a m.down

/-- The lifted connection keeps the original coefficient value exactly. -/
@[simp]
theorem liftConnection_map_apply (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (m : ULift.{l} M) :
    (liftConnection k A M D c).map m = ULift.up (c.map m.down) := rfl

/-- The actual lifted Lie chain component has the original head and tail values. -/
theorem chainMap_lift_tprod (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (n : ℕ) (m : M) (a : Fin n → A) :
    ((chainMap k A (ULift.{l} M) D (liftConnection k A M D c)).f n).hom
        (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      ULift.up (c.map m) ⊗ₜ[k] PiTensorProduct.tprod k a +
        ∑ i : Fin n, ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k (Function.update a i (D (a i))) := by
  simp only [chainMap_f, coefficientLie_tprod, liftConnection_map_apply]

end Lift

section IndependentCoefficientHeights

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

local notation "M'" => ULift.{max u v v' w w' z} M
local notation "N'" => ULift.{max u v v' w w' z} N

/-- The actual independent-height raw coefficient map intertwines the lifted coefficient Lie chain maps. -/
@[reassoc]
theorem chainMap_naturalityAt (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) :
    chainMap k A M' DA (liftConnection k A M DA cA) ≫
        Symmetric.coefficientChainMapAt.{u, v, v', w, w', z} g f hf =
      Symmetric.coefficientChainMapAt.{u, v, v', w, w', z} g f hf ≫
        chainMap k B N' DB (liftConnection k B N DB cB) :=
  chainMap_naturality.{u, v, v', max w w' z} g
    (show M' →ₗ[k] N' from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down)) DA DB
    (liftConnection k A M DA cA) (liftConnection k B N DB cB) hD
    (fun m => congrArg ULift.up (hc m.down))

/-- The actual independent-height normalized coefficient map preserves the same lifted Lie chain operation. -/
@[reassoc]
theorem normalizedChainMap_naturalityAt (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) :
    normalizedChainMap k A M' DA (liftConnection k A M DA cA) ≫
        Symmetric.normalizedCoefficientMapAt.{u, v, v', w, w', z} g f hf =
      Symmetric.normalizedCoefficientMapAt.{u, v, v', w, w', z} g f hf ≫
        normalizedChainMap k B N' DB (liftConnection k B N DB cB) :=
  normalizedChainMap_naturality.{u, v, v', max w w' z} g
    (show M' →ₗ[k] N' from ModuleCat.Algebra.Hochschild.liftLinearMap f)
    (fun a m => congrArg ULift.up (hf a m.down)) DA DB
    (liftConnection k A M DA cA) (liftConnection k B N DB cB) hD
    (fun m => congrArg ULift.up (hc m.down))

/-- The original coefficient values and their independently lifted homology objects have the earned Lie naturality square. -/
@[reassoc]
theorem homologyMap_naturalityAt (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) (n : ℕ) :
    homologyMap k A M' DA (liftConnection k A M DA cA) n ≫
        HomologicalComplex.homologyMap (Symmetric.coefficientChainMapAt.{u, v, v', w, w', z} g f hf) n =
      HomologicalComplex.homologyMap (Symmetric.coefficientChainMapAt.{u, v, v', w, w', z} g f hf) n ≫
        homologyMap k B N' DB (liftConnection k B N DB cB) n := by
  rw [homologyMap, homologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, chainMap_naturalityAt g f hf DA DB cA cB hD hc]

/-- The independent-height normalized homology maps retain the actual connection and algebra naturality. -/
@[reassoc]
theorem normalizedHomologyMap_naturalityAt (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) (n : ℕ) :
    normalizedHomologyMap k A M' DA (liftConnection k A M DA cA) n ≫
        HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMapAt.{u, v, v', w, w', z} g f hf) n =
      HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMapAt.{u, v, v', w, w', z} g f hf) n ≫
        normalizedHomologyMap k B N' DB (liftConnection k B N DB cB) n := by
  rw [normalizedHomologyMap, normalizedHomologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, normalizedChainMap_naturalityAt g f hf DA DB cA cB hD hc]

end IndependentCoefficientHeights

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie
