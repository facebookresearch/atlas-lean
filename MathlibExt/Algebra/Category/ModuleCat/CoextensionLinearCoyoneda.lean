/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedLinearCoyoneda
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison
public import MathlibExt.Algebra.Category.ModuleCat.DualNumberCoefficient
public import MathlibExt.Algebra.Category.ModuleCat.ZModCoextensionRationalCircle
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Coextension, linear Coyoneda and module-valued Ext

Let `k` be a commutative ring and let `R` and `S` be rings with `k`-algebra
structures. Let `f : R →ₐ[k] S`. Restriction to `k` of coextension along `f`
identifies naturally with linear Coyoneda at the restricted regular
`S`-module. It sends a coextension element to its `R`-linear map `S → M`.
The scalar equation for that map and `f.commutes` prove `k`-linearity.

Exact scalar restriction, the right-derived postcomposition comparison,
and the linear Coyoneda/Ext comparison give the module-valued Ext family.
When `S = k`, identity restriction gives a direct base-valued comparison.
The applications identify integer-to-ZMod coextension after integer
restriction and dual-number residue coextension with their linear Hom and
Ext functors. All categories in this module use one carrier universe.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ModuleCat.Algebra

universe u

namespace ModuleCat.CoextensionLinearCoyoneda

variable (k R S : Type u) [CommRing k] [Ring R] [Ring S]
  [Algebra k R] [Algebra k S] (f : R →ₐ[k] S)

abbrev restrictedRegular : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars f.toRingHom).obj (ModuleCat.of S S)

abbrev coextensionToBase : ModuleCat.{u} R ⥤ ModuleCat.{u} k :=
  ModuleCat.coextendScalars f.toRingHom ⋙ ModuleCat.restrictScalars (algebraMap k S)

abbrev represented : ModuleCat.{u} R ⥤ ModuleCat.{u} k :=
  (linearCoyoneda k (ModuleCat.{u} R)).obj (op (restrictedRegular k R S f))

/-- For an `R`-module `M` and `f : R →ₐ[k] S`, base restriction of coextension identifies with
the `k`-module `Hom_R(S_f,M)`. -/
def coextensionBaseEquiv (M : ModuleCat.{u} R) :
    (coextensionToBase k R S f).obj M ≃ₗ[k] (restrictedRegular k R S f ⟶ M) where
  toFun g := ModuleCat.ofHom (X := restrictedRegular k R S f) (Y := M)
    (ModuleCat.CoextendScalars.equiv f.toRingHom M g)
  invFun g := (ModuleCat.CoextendScalars.equiv f.toRingHom M).symm g.hom
  left_inv g := (ModuleCat.CoextendScalars.equiv f.toRingHom M).symm_apply_apply g
  right_inv g := by
    apply ModuleCat.hom_ext
    exact (ModuleCat.CoextendScalars.equiv f.toRingHom M).apply_symm_apply g.hom
  map_add' g h := by
    apply ModuleCat.hom_ext
    exact (ModuleCat.CoextendScalars.equiv f.toRingHom M).map_add g h
  map_smul' a g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change (a • g : (coextensionToBase k R S f).obj M) s = a • (g s : M)
    rw [ModuleCat.restrictScalars.smul_def]
    change ((algebraMap k S a) • (g : (ModuleCat.coextendScalars f.toRingHom).obj M)) s = _
    rw [ModuleCat.CoextendScalars.smul_apply]
    have h := (ModuleCat.CoextendScalars.equiv f.toRingHom M g).map_smul (algebraMap k R a) s
    have h' : g (algebraMap k S a * s) = (algebraMap k R a) • (g s : M) := by
      simpa only [ModuleCat.restrictScalars.smul_def, smul_eq_mul, f.commutes] using h
    have hc : algebraMap k S a * s = s * algebraMap k S a := Algebra.commutes a s
    calc
      g (s * algebraMap k S a) = g (algebraMap k S a * s) :=
        congrArg (fun t : S => g t) hc.symm
      _ = (algebraMap k R a) • (g s : M) := h'
      _ = a • (g s : M) := IsScalarTower.algebraMap_smul R a (g s)

@[simp]
theorem coextensionBaseEquiv_apply (M : ModuleCat.{u} R)
    (g : (coextensionToBase k R S f).obj M) (s : S) :
    coextensionBaseEquiv k R S f M g s = g s := rfl

/-- The maps on Hom spaces give a natural isomorphism between base-restricted coextension and
linear Coyoneda at `S_f`. -/
def coextensionBaseIso : coextensionToBase k R S f ≅ represented k R S f :=
  NatIso.ofComponents (fun M => (coextensionBaseEquiv k R S f M).toModuleIso) (fun h => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change h (g s) = h (g s)
    rfl)

local instance coextension_additive : (ModuleCat.coextendScalars f.toRingHom).Additive :=
  (ModuleCat.restrictCoextendScalarsAdj f.toRingHom).right_adjoint_additive

local instance : HasExt.{u} (ModuleCat.{u} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (ModuleCat.{u} R)

/-- For `f : R →ₐ[k] S`, base restriction of right-derived coextension is the `k`-module-valued
Ext functor at `S_f`. -/
def rightDerivedCoextensionBaseExtIso (n : ℕ) :
    (ModuleCat.coextendScalars f.toRingHom).rightDerived n ⋙
        ModuleCat.restrictScalars (algebraMap k S) ≅
      Abelian.linearExtFunctorObj k (restrictedRegular k R S f) n :=
  (Functor.rightDerivedCompIso (ModuleCat.coextendScalars f.toRingHom)
    (ModuleCat.restrictScalars (algebraMap k S)) n).symm ≪≫
      Functor.rightDerivedIsoOfNatIso (coextensionBaseIso k R S f) n ≪≫
        Abelian.rightDerivedLinearCoyonedaIsoExtFunctorObj k (restrictedRegular k R S f) n

end ModuleCat.CoextensionLinearCoyoneda

namespace ModuleCat.CoextensionLinearCoyoneda

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (f : R →ₐ[k] k)

/-- For `f : R →ₐ[k] k`, coextension is the `k`-linear Hom functor at the residue module `k_f`. -/
def coextensionSelfBaseIso :
    ModuleCat.coextendScalars f.toRingHom ≅ represented k R k f := by
  let U : ModuleCat.{u} k ⥤ ModuleCat.{u} k := ModuleCat.restrictScalars (algebraMap k k)
  let eU : U ≅ 𝟭 (ModuleCat.{u} k) :=
    ModuleCat.restrictScalarsId' (algebraMap k k) (by ext a; rfl)
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} k := ModuleCat.coextendScalars f.toRingHom
  exact (Functor.rightUnitor F).symm ≪≫ (Functor.isoWhiskerLeft F eU).symm ≪≫
    coextensionBaseIso k R k f

local instance coextensionSelf_additive : (ModuleCat.coextendScalars f.toRingHom).Additive :=
  (ModuleCat.restrictCoextendScalarsAdj f.toRingHom).right_adjoint_additive

local instance : HasExt.{u} (ModuleCat.{u} R) :=
  CategoryTheory.hasExt_of_enoughProjectives (ModuleCat.{u} R)

/-- For `f : R →ₐ[k] k`, right-derived coextension is naturally the `k`-module-valued Ext family
at `k_f`. -/
def rightDerivedCoextensionSelfExtIso (n : ℕ) :
    (ModuleCat.coextendScalars f.toRingHom).rightDerived n ≅
      Abelian.linearExtFunctorObj k (restrictedRegular k R k f) n :=
  Functor.rightDerivedIsoOfNatIso (coextensionSelfBaseIso k R f) n ≪≫
    Abelian.rightDerivedLinearCoyonedaIsoExtFunctorObj k (restrictedRegular k R k f) n

end ModuleCat.CoextensionLinearCoyoneda


namespace ModuleCat.CoextensionLinearCoyoneda

local instance : HasExt.{0} (ModuleCat.{0} ℤ) :=
  CategoryTheory.hasExt_of_enoughProjectives (ModuleCat.{0} ℤ)

/-- Integer restriction of coextension along `ℤ → ℤ/m` is linear Coyoneda over `ℤ` at the
integer module `ℤ/m`. -/
def zmodCoextensionUnderlyingIso (m : ℕ) :
    ZModCoextension.coextension m ⋙ ModuleCat.restrictScalars (Int.castRingHom (ZMod m)) ≅
      (linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj
        (op ((ModuleCat.restrictScalars (Int.castRingHom (ZMod m))).obj
          (ModuleCat.of (ZMod m) (ZMod m)))) := by
  simpa [coextensionToBase, represented, restrictedRegular, ZModCoextension.coextension] using
    coextensionBaseIso ℤ ℤ (ZMod m) (Int.castRingHom (ZMod m)).toIntAlgHom

/-- Integer restriction of right-derived coextension along `ℤ → ℤ/m` is the ordinary integer Ext
family at `ℤ/m`. -/
def zmodRightDerivedUnderlyingExtIso (m q : ℕ) :
    (ZModCoextension.coextension m).rightDerived q ⋙
        ModuleCat.restrictScalars (Int.castRingHom (ZMod m)) ≅
      Abelian.linearExtFunctorObj ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom (ZMod m))).obj
          (ModuleCat.of (ZMod m) (ZMod m))) q := by
  simpa [coextensionToBase, represented, restrictedRegular, ZModCoextension.coextension] using
    rightDerivedCoextensionBaseExtIso ℤ ℤ (ZMod m) (Int.castRingHom (ZMod m)).toIntAlgHom q

end ModuleCat.CoextensionLinearCoyoneda

namespace ModuleCat.CoextensionLinearCoyoneda

variable (k : Type u) [Field k]

local instance dualCoefficient_additive :
    (ModuleCat.DualNumberCoinduction.coefficientFunctor.{u, 0} k).Additive :=
  (ModuleCat.restrictCoextendScalarsAdj
    (ModuleCat.DualNumberCoinduction.coefficientMap k)).right_adjoint_additive

local instance : HasExt.{u} (ModuleCat.{u} (TrivSqZeroExt k k)) :=
  CategoryTheory.hasExt_of_enoughProjectives (ModuleCat.{u} (TrivSqZeroExt k k))

/-- For a field `k`, dual-number residue coextension `Hom_R(k,-)` is linear Coyoneda over `k` at
the residue module. -/
def dualCoefficientFunctorIsoLinearCoyoneda :
    ModuleCat.DualNumberCoinduction.coefficientFunctor.{u, 0} k ≅
      (linearCoyoneda k (ModuleCat.{u} (TrivSqZeroExt k k))).obj
        (op (ModuleCat.DualNumberCoinduction.CoefficientObject.{u, 0} k)) :=
  coextensionSelfBaseIso k (TrivSqZeroExt k k) (TrivSqZeroExt.fstHom k k k)

/-- For a field `k`, right-derived dual-number residue coextension is naturally the `k`-linear
Ext family at that residue. -/
def dualCoefficientRightDerivedIsoLinearExt (q : ℕ) :
    (ModuleCat.DualNumberCoinduction.coefficientFunctor.{u, 0} k).rightDerived q ≅
      Abelian.linearExtFunctorObj k
        (ModuleCat.DualNumberCoinduction.CoefficientObject.{u, 0} k) q :=
  rightDerivedCoextensionSelfExtIso k (TrivSqZeroExt k k) (TrivSqZeroExt.fstHom k k k) q

end ModuleCat.CoextensionLinearCoyoneda

