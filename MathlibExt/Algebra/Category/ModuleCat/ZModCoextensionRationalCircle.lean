/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Rational-circle characters and integer quotient coextension

For a positive integer `m`, the fraction character `ℤ/m → ℚ/ℤ`,
`a ↦ a/m`, identifies `ℤ/m` with the subgroup annihilated by `m`.
The restriction/coextension adjunction sends this character to
`a ↦ (s ↦ as/m)`, giving an isomorphism
`Hom_ℤ(ℤ/m,ℚ/ℤ) ≅ ℤ/m` of `ℤ/m`-modules.

Under this isomorphism, multiplication by an integer `c` on `ℚ/ℤ`
becomes multiplication by its residue on the regular `ℤ/m`-module.
The regular module is injective: integer scalar restriction is exact,
and its right adjoint takes the injective integer module `ℚ/ℤ` to this
coextended module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.ZModCoextension

abbrev IntegerCategory := ModuleCat.{0} ℤ
abbrev QuotientCategory (m : ℕ) := ModuleCat.{0} (ZMod m)
abbrev RationalCircle := AddCircle (1 : ℚ)
abbrev rationalCircle : IntegerCategory := ModuleCat.of ℤ RationalCircle
abbrev regular (m : ℕ) : QuotientCategory m := ModuleCat.of (ZMod m) (ZMod m)
abbrev coextension (m : ℕ) : IntegerCategory ⥤ QuotientCategory m :=
  ModuleCat.coextendScalars (Int.castRingHom (ZMod m))

instance coextension_additive (m : ℕ) : (coextension m).Additive :=
  (ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom (ZMod m))).right_adjoint_additive

local instance : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩

instance rationalCircle_injective : Injective rationalCircle :=
  (AddCommGrpCat.injective_as_module_iff RationalCircle).mpr (by infer_instance)

/-- The integer residue `a ∈ ℤ/m` defines the fraction character `a/m` in `ℚ/ℤ`. -/
def character (m : ℕ) : ZMod m →+ RationalCircle :=
  ZMod.lift m ⟨CharacterModule.int.divByNat m, CharacterModule.int.divByNat_self m⟩

@[simp]
theorem character_intCast (m : ℕ) (z : ℤ) :
    character m (z : ZMod m) = (((z : ℚ) / (m : ℚ) : ℚ) : RationalCircle) := by
  rw [character, ZMod.lift_coe]
  change z • (((m : ℚ)⁻¹ : ℚ) : RationalCircle) = _
  rw [← AddCircle.coe_zsmul]
  congr 1
  simp only [zsmul_eq_mul, div_eq_mul_inv]

/-- For `m > 0`, the fraction character `ℤ/m → ℚ/ℤ` is injective. -/
theorem character_injective (m : ℕ) (hm : 0 < m) : Function.Injective (character m) := by
  change Function.Injective (ZMod.lift m
    ⟨CharacterModule.int.divByNat m, CharacterModule.int.divByNat_self m⟩)
  apply (ZMod.lift_injective (n := m)).2
  intro z hz
  have hz₁ : character m (z : ZMod m) = 0 := by
    simpa only [character, ZMod.lift_coe] using hz
  have hz' : (((z : ℚ) / (m : ℚ) : ℚ) : RationalCircle) = 0 :=
    (character_intCast m z).symm.trans hz₁
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp hz'
  have ha' : (a : ℚ) = (z : ℚ) / (m : ℚ) := by
    simpa only [zsmul_eq_mul, mul_one] using ha
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hq : (a : ℚ) * (m : ℚ) = (z : ℚ) := (eq_div_iff hm').mp ha'
  have hi : a * (m : ℤ) = z := by
    simpa only [← Int.cast_natCast, ← Int.cast_mul, Int.cast_inj] using hq
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨a, by simpa only [mul_comm] using hi.symm⟩

/-- For `m > 0`, every element of `ℚ/ℤ` annihilated by `m` is a fraction character of an element
of `ℤ/m`. -/
theorem character_surjective_on_torsion (m : ℕ) (hm : 0 < m) (x : RationalCircle)
    (hx : m • x = 0) : ∃ a : ZMod m, character m a = x := by
  obtain ⟨a, ha, hax⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hm).mp hx
  refine ⟨a, ?_⟩
  rw [show (a : ZMod m) = ((a : ℤ) : ZMod m) by simp, character_intCast]
  simpa only [Int.cast_natCast, mul_one] using hax

/-- Multiplication by the integer `c` on the integer module `ℚ/ℤ`. -/
def rationalScalar (c : ℤ) : rationalCircle ⟶ rationalCircle :=
  ModuleCat.ofHom (c • (LinearMap.id : RationalCircle →ₗ[ℤ] RationalCircle))

/-- Multiplication by the residue of `c : ℤ` on the regular `ℤ/m`-module. -/
def regularScalar (m : ℕ) (c : ℤ) : regular m ⟶ regular m :=
  ModuleCat.ofHom ((c : ZMod m) • (LinearMap.id : ZMod m →ₗ[ZMod m] ZMod m))

@[simp]
theorem regularScalar_apply (m : ℕ) (c : ℤ) (x : ZMod m) :
    regularScalar m c x = (c : ZMod m) * x := rfl

/-- The fraction character as an integer-linear map from the regular `ℤ/m`-module restricted
along `ℤ → ℤ/m`. -/
def integerCharacterMap (m : ℕ) :
    (ModuleCat.restrictScalars (Int.castRingHom (ZMod m))).obj (regular m) ⟶ rationalCircle :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars (Int.castRingHom (ZMod m))).obj (regular m))
    { toFun := character m
      map_add' := (character m).map_add
      map_smul' := by
        intro c a
        rw [ModuleCat.restrictScalars.smul_def]
        change character m ((c : ZMod m) * a) = c • character m a
        simpa only [zsmul_eq_mul] using (character m).toIntLinearMap.map_smul c a }

/-- The adjunction sends the fraction character to the coextension map `a ↦ (s ↦ as/m)`. -/
def coextensionCharacter (m : ℕ) : regular m ⟶ (coextension m).obj rationalCircle :=
  (ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom (ZMod m))).homEquiv
    (regular m) rationalCircle (integerCharacterMap m)

@[simp]
theorem coextensionCharacter_apply (m : ℕ) (a s : ZMod m) :
    coextensionCharacter m a s = character m (s * a) := rfl

@[simp]
theorem coextensionCharacter_one (m : ℕ) (a : ZMod m) :
    coextensionCharacter m a 1 = character m a := by simp

/-- An integer-linear map `ℤ/m → ℚ/ℤ` is determined by its value at one. -/
theorem coextension_ext_one (m : ℕ) {g h : (coextension m).obj rationalCircle}
    (h₁ : g 1 = h 1) : g = h := by
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro s
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective s
  have hg : g (a : ZMod m) = a • g 1 := by
    simpa only [ModuleCat.restrictScalars.smul_def, smul_eq_mul, mul_one] using
      (ModuleCat.CoextendScalars.equiv (Int.castRingHom (ZMod m)) rationalCircle g).
        map_smul a (1 : ZMod m)
  have hh : h (a : ZMod m) = a • h 1 := by
    simpa only [ModuleCat.restrictScalars.smul_def, smul_eq_mul, mul_one] using
      (ModuleCat.CoextendScalars.equiv (Int.castRingHom (ZMod m)) rationalCircle h).
        map_smul a (1 : ZMod m)
  exact hg.trans ((congrArg (fun x : RationalCircle => a • x) h₁).trans hh.symm)

/-- The value at one of an integer-linear map `ℤ/m → ℚ/ℤ` is annihilated by `m`. -/
theorem coextension_one_torsion (m : ℕ) (g : (coextension m).obj rationalCircle) :
    m • g 1 = 0 := by
  let M := (ModuleCat.restrictScalars (Int.castRingHom (ZMod m))).obj (regular m)
  have hz : (m : ℤ) • (1 : M) = 0 := by
    rw [ModuleCat.restrictScalars.smul_def]
    change ((m : ℤ) : ZMod m) * 1 = 0
    rw [Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have h := (ModuleCat.CoextendScalars.equiv (Int.castRingHom (ZMod m)) rationalCircle g).
    map_smul (m : ℤ) (1 : ZMod m)
  rw [hz, map_zero] at h
  simpa using h.symm

theorem coextensionCharacter_bijective (m : ℕ) (hm : 0 < m) :
    Function.Bijective (coextensionCharacter m) := by
  constructor
  · intro a b hab
    apply character_injective m hm
    have h := congrArg (fun g : (coextension m).obj rationalCircle => g 1) hab
    simpa only [coextensionCharacter_one] using h
  · intro g
    obtain ⟨a, ha⟩ := character_surjective_on_torsion m hm (g 1) (coextension_one_torsion m g)
    exact ⟨a, coextension_ext_one m (by simpa only [coextensionCharacter_one] using ha)⟩

/-- For `m > 0`, the fraction character identifies coextension of `ℚ/ℤ` along `ℤ → ℤ/m` with the
regular `ℤ/m`-module. -/
def termIso (m : ℕ) (hm : 0 < m) : (coextension m).obj rationalCircle ≅ regular m :=
  (LinearEquiv.ofBijective (coextensionCharacter m).hom
    (coextensionCharacter_bijective m hm)).toModuleIso.symm

/-- For `m > 0`, the regular `ℤ/m`-module is injective, by its rational-circle coextension
comparison. -/
theorem regular_injective (m : ℕ) (hm : 0 < m) : Injective (regular m) :=
  Injective.of_iso (termIso m hm)
    ((ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom (ZMod m))).map_injective
      rationalCircle (by infer_instance))

/-- The coextension character intertwines integer multiplication on `ℚ/ℤ` with the regular
quotient- module scalar map. -/
theorem coextensionCharacter_integerScalar (m : ℕ) (c : ℤ) :
    coextensionCharacter m ≫ (coextension m).map (rationalScalar c) =
      regularScalar m c ≫ coextensionCharacter m := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply coextension_ext_one m
  change c • character m a = character m ((c : ZMod m) * a)
  simpa only [zsmul_eq_mul] using ((character m).toIntLinearMap.map_smul c a).symm

/-- For `m > 0`, the coextension term comparison intertwines multiplication by `c : ℤ` with its
residue on the regular module. -/
theorem termIso_integerScalar (m : ℕ) (hm : 0 < m) (c : ℤ) :
    (coextension m).map (rationalScalar c) ≫ (termIso m hm).hom =
      (termIso m hm).hom ≫ regularScalar m c := by
  apply (cancel_epi (termIso m hm).inv).mp
  change coextensionCharacter m ≫ ((coextension m).map (rationalScalar c) ≫ (termIso m hm).hom) =
    coextensionCharacter m ≫ ((termIso m hm).hom ≫ regularScalar m c)
  have hA : coextensionCharacter m ≫ (termIso m hm).hom = 𝟙 (regular m) :=
    (termIso m hm).inv_hom_id
  calc
    _ = (coextensionCharacter m ≫ (coextension m).map (rationalScalar c)) ≫ (termIso m hm).hom :=
      (Category.assoc _ _ _).symm
    _ = (regularScalar m c ≫ coextensionCharacter m) ≫ (termIso m hm).hom := by
      rw [coextensionCharacter_integerScalar]
    _ = regularScalar m c := by rw [Category.assoc, hA, Category.comp_id]
    _ = _ := by rw [← Category.assoc, hA, Category.id_comp]

end ModuleCat.ZModCoextension
