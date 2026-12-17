/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.RingTheory.Flat.Localization
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionCoherence

/-!
# Localized scalar extension and ordinary right derivation

A scalar-extension functor is exact when its coefficient ring is flat.
Localization supplies that flatness. The resolved coefficient modules remain
arbitrary, and the ring and carrier universes are independent.

The ordinary derived localization unit and counit retain their native
extension/restriction maps through the canonical composition comparisons.
For two successive coefficient localizations, the native scalar-extension
tower isomorphism agrees with the two derived comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uR uS uT v

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The exact-target comparison for the identity target functor is the identity
map in every ordinary right-derived degree. -/
theorem rightDerivedCompIso_id_hom_app (F : C ⥤ D) [F.Additive] (n : ℕ) (X : C) :
    (F.rightDerivedCompIso (𝟭 D) n).hom.app X = 𝟙 _ := by
  let a := (F.rightDerivedCompIso (𝟭 D) n).hom.app X
  have h : a = a ≫ a := rightDerivedCompIso_comp_hom_app F (𝟭 D) (𝟭 D) n X
  exact ((cancel_epi a).mp ((Category.comp_id a).trans h)).symm

end CategoryTheory.Functor

namespace ModuleCat

section IndependentComposition

variable {R : Type uR} [CommRing R] {S : Type uS} [CommRing S]
  {T : Type uT} [CommRing T]

/-- Scalar extension along two commutative ring maps composes through the native
composed adjunction and the restriction-of-scalars composition isomorphism. -/
def extendScalarsCompIso (f : R →+* S) (g : S →+* T) :
    (extendScalars (g.comp f) :
      ModuleCat.{max v uR uS uT} R ⥤ ModuleCat.{max v uR uS uT} T) ≅
      (extendScalars f :
        ModuleCat.{max v uR uS uT} R ⥤ ModuleCat.{max v uR uS uT} S) ⋙
      (extendScalars g :
        ModuleCat.{max v uR uS uT} S ⥤ ModuleCat.{max v uR uS uT} T) := by
  let a_f :
      (extendScalars f :
        ModuleCat.{max v uR uS uT} R ⥤ ModuleCat.{max v uR uS uT} S) ⊣
      (restrictScalars f :
        ModuleCat.{max v uR uS uT} S ⥤ ModuleCat.{max v uR uS uT} R) :=
    extendRestrictScalarsAdj f
  let a_g :
      (extendScalars g :
        ModuleCat.{max v uR uS uT} S ⥤ ModuleCat.{max v uR uS uT} T) ⊣
      (restrictScalars g :
        ModuleCat.{max v uR uS uT} T ⥤ ModuleCat.{max v uR uS uT} S) :=
    extendRestrictScalarsAdj g
  let a_gf :
      (extendScalars (g.comp f) :
        ModuleCat.{max v uR uS uT} R ⥤ ModuleCat.{max v uR uS uT} T) ⊣
      (restrictScalars (g.comp f) :
        ModuleCat.{max v uR uS uT} T ⥤ ModuleCat.{max v uR uS uT} R) :=
    extendRestrictScalarsAdj (g.comp f)
  exact (conjugateIsoEquiv (a_f.comp a_g) a_gf).symm (restrictScalarsComp f g).symm

end IndependentComposition

section Exactness

variable {R : Type uR} [CommRing R] {S : Type uS} [CommRing S] (f : R →+* S)

local instance : Algebra R S := f.toAlgebra

/-- Scalar extension is additive on pure tensors. -/
instance extendScalars_additive :
    (extendScalars.{uR, uS, v} f).Additive where
  map_add p q := by
    apply ExtendScalars.hom_ext
    intro x
    simp [ExtendScalars.map_tmul, TensorProduct.tmul_add]

/-- Flatness of the coefficient ring makes scalar extension exact on short
complexes of arbitrary modules. -/
theorem extendScalars_map_exact_of_flat [Module.Flat R S]
    (K : ShortComplex (ModuleCat.{v} R)) (hK : K.Exact) :
    (K.map (extendScalars.{uR, uS, v} f)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hK ⊢
  change Function.Exact (K.f.hom.lTensor S) (K.g.hom.lTensor S)
  exact Module.Flat.lTensor_exact S hK

/-- Coefficient-ring flatness gives both finite exactness instances for scalar
extension, with no flatness condition on the modules. -/
theorem extendScalars_finiteExact_of_flat [Module.Flat R S] :
    PreservesFiniteLimits (extendScalars.{uR, uS, v} f) ∧
      PreservesFiniteColimits (extendScalars.{uR, uS, v} f) :=
  ((Functor.exact_tfae (extendScalars.{uR, uS, v} f)).out 2 4).mp
    (by exact extendScalars_map_exact_of_flat f)

/-- A localization of the coefficient ring earns exact scalar extension on
arbitrary module inputs. -/
theorem extendScalars_finiteExact_of_isLocalization
    (M : Submonoid R) [IsLocalization M S] :
    PreservesFiniteLimits (extendScalars.{uR, uS, v} f) ∧
      PreservesFiniteColimits (extendScalars.{uR, uS, v} f) := by
  letI : Module.Flat R S := IsLocalization.flat S M
  exact extendScalars_finiteExact_of_flat f

end Exactness

section UnitCounit

variable {R : Type uR} [CommRing R] {S : Type uS} [CommRing S] (f : R →+* S)
  (M : Submonoid R)

local instance : Algebra R S := f.toAlgebra

variable [IsLocalization M S]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

local notation "MR" => ModuleCat.{max v uR uS} R
local notation "MS" => ModuleCat.{max v uR uS} S
local notation "L" => (extendScalars f : MR ⥤ MS)
local notation "R₀" => (restrictScalars f : MS ⥤ MR)
local notation "ad" => (extendRestrictScalarsAdj f : L ⊣ R₀)

local instance : PreservesFiniteLimits L :=
  (extendScalars_finiteExact_of_isLocalization f M).1

local instance : PreservesFiniteColimits L :=
  (extendScalars_finiteExact_of_isLocalization f M).2

include M

/-- Right derivation of the original scalar-extension unit agrees with the
native unit on the derived object followed by the inverse extension comparison. -/
@[reassoc]
theorem rightDerived_extension_unit_compare (F : C ⥤ MR) [F.Additive] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F ad.unit) n).app X ≫
        ((F ⋙ L).rightDerivedCompIso R₀ n).hom.app X =
      ad.unit.app ((F.rightDerived n).obj X) ≫
        R₀.map ((F.rightDerivedCompIso L n).inv.app X) := by
  have h := Functor.rightDerivedCompIso_hom_naturality_target_app F (𝟭 MR)
    (L ⋙ R₀) ad.unit n X
  rw [Functor.rightDerivedCompIso_id_hom_app, Category.id_comp,
    Functor.rightDerivedCompIso_comp_hom_app F L R₀ n X] at h
  exact (Iso.eq_comp_inv (R₀.mapIso ((F.rightDerivedCompIso L n).app X))).mpr
    ((Category.assoc ((NatTrans.rightDerived (whiskerLeft F ad.unit) n).app X)
      (((F ⋙ L).rightDerivedCompIso R₀ n).hom.app X)
      (R₀.map ((F.rightDerivedCompIso L n).hom.app X))).trans h)

/-- The derived scalar-restriction counit is the native counit on the derived
object after mapping the restriction comparison by scalar extension. -/
@[reassoc]
theorem rightDerived_extension_counit_compare (F : C ⥤ MS) [F.Additive] (n : ℕ) (X : C) :
    ((F ⋙ R₀).rightDerivedCompIso L n).inv.app X ≫
        (NatTrans.rightDerived (whiskerLeft F ad.counit) n).app X =
      L.map ((F.rightDerivedCompIso R₀ n).hom.app X) ≫
        ad.counit.app ((F.rightDerived n).obj X) := by
  have h := Functor.rightDerivedCompIso_hom_naturality_target_app F (R₀ ⋙ L)
    (𝟭 MS) ad.counit n X
  rw [Functor.rightDerivedCompIso_id_hom_app, Category.comp_id,
    Functor.rightDerivedCompIso_comp_hom_app F R₀ L n X] at h
  exact (Iso.inv_comp_eq (((F ⋙ R₀).rightDerivedCompIso L n).app X)).mpr h

end UnitCounit

section Tower

variable {R : Type uR} [CommRing R] {S : Type uS} [CommRing S]
  {T : Type uT} [CommRing T] (f : R →+* S) (g : S →+* T)
  (M : Submonoid R) (N : Submonoid S)

local instance : Algebra R S := f.toAlgebra
local instance : Algebra S T := g.toAlgebra
local instance : Algebra R T := (g.comp f).toAlgebra

variable [IsLocalization M S] [IsLocalization N T]

local instance : IsScalarTower R S T where
  smul_assoc r s t := by
    change g (f r * s) * t = g (f r) * (g s * t)
    rw [map_mul, mul_assoc]

local instance : Module.Flat R S := IsLocalization.flat S M
local instance : Module.Flat S T := IsLocalization.flat T N
local instance : Module.Flat R T := Module.Flat.trans R S T

local notation "MR" => ModuleCat.{max v uR uS uT} R
local notation "MS" => ModuleCat.{max v uR uS uT} S
local notation "MT" => ModuleCat.{max v uR uS uT} T
local notation "L" => (extendScalars f : MR ⥤ MS)
local notation "H" => (extendScalars g : MS ⥤ MT)
local notation "LH" => (extendScalars (g.comp f) : MR ⥤ MT)
local notation "θ" => (extendScalarsCompIso f g : LH ≅ L ⋙ H)

local instance : PreservesFiniteLimits L := (extendScalars_finiteExact_of_flat f).1
local instance : PreservesFiniteColimits L := (extendScalars_finiteExact_of_flat f).2
local instance : PreservesFiniteLimits H := (extendScalars_finiteExact_of_flat g).1
local instance : PreservesFiniteColimits H := (extendScalars_finiteExact_of_flat g).2
local instance : PreservesFiniteLimits LH :=
  (extendScalars_finiteExact_of_flat (g.comp f)).1
local instance : PreservesFiniteColimits LH :=
  (extendScalars_finiteExact_of_flat (g.comp f)).2

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

include M N

/-- The native semilinear tower map intertwines the direct derived comparison
with both successive comparisons, in every degree and at every source object. -/
@[reassoc]
theorem rightDerived_scalar_extension_tower_compare (F : C ⥤ MR) [F.Additive]
    (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F θ.hom) n).app X ≫
        ((F ⋙ L).rightDerivedCompIso H n).hom.app X ≫
        H.map ((F.rightDerivedCompIso L n).hom.app X) =
      (F.rightDerivedCompIso LH n).hom.app X ≫
        θ.hom.app ((F.rightDerived n).obj X) := by
  have h := Functor.rightDerivedCompIso_hom_naturality_target_app F LH (L ⋙ H) θ.hom n X
  rw [Functor.rightDerivedCompIso_comp_hom_app F L H n X] at h
  exact h

end Tower

end ModuleCat
