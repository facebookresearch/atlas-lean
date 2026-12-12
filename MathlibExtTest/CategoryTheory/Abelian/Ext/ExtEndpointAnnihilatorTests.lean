/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.EndpointAnnihilators
public import MathlibExt.CategoryTheory.Preadditive.KilledBy
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ext
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Actual extension classes and endpoint annihilators

The nonsplit row `Z/2 → Z/4 → Z/2` gives a nonzero native degree-one Ext
class. Both endpoint ideals contain `(2)`, which kills this class without
making it zero. The row `Z/3 → Z/6 → Z/2` gives another native degree-one
class, formed before the ideal comparison. Its endpoint ideals contain
`(3)` and `(2)`; their sum contains `1 = 3 - 2`, so the class is zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace MathlibExtTest.ExtEndpointAnnihilators

private abbrev C := ModuleCat.{0} ℤ
private abbrev Two : C := ModuleCat.of ℤ (ZMod 2)
private abbrev Three : C := ModuleCat.of ℤ (ZMod 3)
private abbrev Four : C := ModuleCat.of ℤ (ZMod 4)
private abbrev Six : C := ModuleCat.of ℤ (ZMod 6)

private theorem two_killed : IsKilledBy Two 2 := by
  change 2 • (𝟙 Two : Two ⟶ Two) = 0
  ext x
  change (2 : ℕ) • x = (0 : ZMod 2)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem three_killed : IsKilledBy Three 3 := by
  change 3 • (𝟙 Three : Three ⟶ Three) = 0
  ext x
  change (3 : ℕ) • x = (0 : ZMod 3)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private def inclusion22Add : ZMod 2 →+ ZMod 4 :=
  ZMod.lift 2 ⟨2 • Int.castAddHom (ZMod 4), by decide⟩

private def inclusion22 : Two ⟶ Four := ModuleCat.ofHom inclusion22Add.toIntLinearMap

private def quotient22 : Four ⟶ Two :=
  ModuleCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

private theorem inclusion22_one : inclusion22.hom (1 : ZMod 2) = (2 : ZMod 4) := by
  change inclusion22Add (1 : ZMod 2) = (2 : ZMod 4)
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, inclusion22Add, ZMod.lift_coe]
  decide

private theorem quotient22_one : quotient22.hom (1 : ZMod 4) = (1 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) = 1
  exact map_one _

private theorem quotient22_two : quotient22.hom (2 : ZMod 4) = (0 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0
  decide

private theorem quotient22_three : quotient22.hom (3 : ZMod 4) = (1 : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (3 : ZMod 4) = 1
  decide

private theorem inclusion22_mono : Mono inclusion22 :=
  (ModuleCat.mono_iff_injective inclusion22).mpr (by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · have h' : (0 : ZMod 4) = 2 :=
        inclusion22.hom.map_zero.symm.trans (h.trans inclusion22_one)
      exact False.elim ((by decide : (0 : ZMod 4) ≠ 2) h')
    · have h' : (2 : ZMod 4) = 0 :=
        inclusion22_one.symm.trans (h.trans inclusion22.hom.map_zero)
      exact False.elim ((by decide : (2 : ZMod 4) ≠ 0) h')
    · rfl)

private theorem quotient22_epi : Epi quotient22 :=
  (ModuleCat.epi_iff_surjective quotient22).mpr
    (ZMod.castHom_surjective (by norm_num : 2 ∣ 4))

private def row22 : ShortComplex C := ShortComplex.mk inclusion22 quotient22 (by
  ext x
  change quotient22.hom (inclusion22.hom x) = (0 : ZMod 2)
  fin_cases x
  · exact (congrArg quotient22.hom inclusion22.hom.map_zero).trans quotient22.hom.map_zero
  · exact (congrArg quotient22.hom inclusion22_one).trans quotient22_two)

private theorem row22_shortExact : row22.ShortExact where
  exact := by
    rw [row22.exact_iff_of_hasForget]
    change ∀ x : ZMod 4, quotient22.hom x = 0 → ∃ y : ZMod 2, inclusion22.hom y = x
    intro x hx
    fin_cases x
    · exact ⟨0, inclusion22.hom.map_zero⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (quotient22_one.symm.trans hx))
    · exact ⟨1, inclusion22_one⟩
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (quotient22_three.symm.trans hx))
  mono_f := inclusion22_mono
  epi_g := quotient22_epi

private theorem quotient22_no_section (s : Two ⟶ Four) : s ≫ quotient22 ≠ 𝟙 Two := by
  intro hs
  have hk := two_killed.nsmul_hom_source s
  have h2 := congrArg (fun f : Two ⟶ Four => f.hom (1 : ZMod 2)) hk
  have hv := congrArg (fun f : Two ⟶ Two => f.hom (1 : ZMod 2)) hs
  change (2 : ℕ) • s.hom (1 : ZMod 2) = 0 at h2
  change quotient22.hom (s.hom (1 : ZMod 2)) = (1 : ZMod 2) at hv
  generalize s.hom (1 : ZMod 2) = z at h2 hv
  fin_cases z
  · exact (by decide : (0 : ZMod 2) ≠ 1) (quotient22.hom.map_zero.symm.trans hv)
  · exact (by decide : (2 : ℕ) • (1 : ZMod 4) ≠ 0) h2
  · exact (by decide : (0 : ZMod 2) ≠ 1) (quotient22_two.symm.trans hv)
  · exact (by decide : (2 : ℕ) • (3 : ZMod 4) ≠ 0) h2

private def noncoprimeClass : Abelian.Ext.{0} Two Two 1 := row22_shortExact.extClass

private theorem noncoprimeClass_ne_zero : noncoprimeClass ≠ 0 := by
  intro hzero
  change row22_shortExact.extClass = 0 at hzero
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ row22_shortExact
    (X := Two) (Abelian.Ext.mk₀ (𝟙 Two)) (n₁ := 1) rfl
    ((Abelian.Ext.mk₀_id_comp row22_shortExact.extClass).trans hzero)
  let s := Abelian.Ext.addEquiv₀ x
  have hsClass : Abelian.Ext.mk₀ s = x := Abelian.Ext.mk₀_addEquiv₀_apply x
  have hs : s ≫ quotient22 = 𝟙 Two := by
    apply (Abelian.Ext.mk₀_bijective Two Two).injective
    calc
      (Abelian.Ext.mk₀ (s ≫ quotient22) : Abelian.Ext.{0} Two Two 0) =
          (Abelian.Ext.mk₀ s).comp (Abelian.Ext.mk₀ quotient22) (add_zero 0) :=
        (Abelian.Ext.mk₀_comp_mk₀ s quotient22).symm
      _ = x.comp (Abelian.Ext.mk₀ row22.g) (add_zero 0) := by rw [hsClass]; rfl
      _ = Abelian.Ext.mk₀ (𝟙 Two) := hx
  exact quotient22_no_section s hs

private def inclusion23Add : ZMod 3 →+ ZMod 6 :=
  ZMod.lift 3 ⟨2 • Int.castAddHom (ZMod 6), by decide⟩

private def inclusion23 : Three ⟶ Six := ModuleCat.ofHom inclusion23Add.toIntLinearMap

private def quotient23 : Six ⟶ Two :=
  ModuleCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.toIntLinearMap

private theorem inclusion23_one : inclusion23.hom (1 : ZMod 3) = (2 : ZMod 6) := by
  change inclusion23Add (1 : ZMod 3) = (2 : ZMod 6)
  rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl, inclusion23Add, ZMod.lift_coe]
  decide

private theorem inclusion23_two : inclusion23.hom (2 : ZMod 3) = (4 : ZMod 6) := by
  change inclusion23Add (2 : ZMod 3) = (4 : ZMod 6)
  rw [show (2 : ZMod 3) = ((2 : ℤ) : ZMod 3) from rfl, inclusion23Add, ZMod.lift_coe]
  decide

private theorem inclusion23_mono : Mono inclusion23 :=
  (ModuleCat.mono_iff_injective inclusion23).mpr (by
    intro x y h
    fin_cases x <;> fin_cases y
    · rfl
    · have h' : (0 : ZMod 6) = 2 :=
        inclusion23.hom.map_zero.symm.trans (h.trans inclusion23_one)
      exact False.elim ((by decide : (0 : ZMod 6) ≠ 2) h')
    · have h' : (0 : ZMod 6) = 4 :=
        inclusion23.hom.map_zero.symm.trans (h.trans inclusion23_two)
      exact False.elim ((by decide : (0 : ZMod 6) ≠ 4) h')
    · have h' : (2 : ZMod 6) = 0 :=
        inclusion23_one.symm.trans (h.trans inclusion23.hom.map_zero)
      exact False.elim ((by decide : (2 : ZMod 6) ≠ 0) h')
    · rfl
    · have h' : (2 : ZMod 6) = 4 := inclusion23_one.symm.trans (h.trans inclusion23_two)
      exact False.elim ((by decide : (2 : ZMod 6) ≠ 4) h')
    · have h' : (4 : ZMod 6) = 0 :=
        inclusion23_two.symm.trans (h.trans inclusion23.hom.map_zero)
      exact False.elim ((by decide : (4 : ZMod 6) ≠ 0) h')
    · have h' : (4 : ZMod 6) = 2 := inclusion23_two.symm.trans (h.trans inclusion23_one)
      exact False.elim ((by decide : (4 : ZMod 6) ≠ 2) h')
    · rfl)

private theorem quotient23_epi : Epi quotient23 :=
  (ModuleCat.epi_iff_surjective quotient23).mpr
    (ZMod.castHom_surjective (by norm_num : 2 ∣ 6))

private theorem quotient23_coe (k : ℤ) :
    quotient23.hom (k : ZMod 6) = (k : ZMod 2) := by
  change ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) (k : ZMod 6) = (k : ZMod 2)
  exact map_intCast _ k

private def row23 : ShortComplex C := ShortComplex.mk inclusion23 quotient23 (by
  ext x
  change quotient23.hom (inclusion23.hom x) = (0 : ZMod 2)
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective (n := 3) x
  have hk : (k : ZMod 3) = k • (1 : ZMod 3) := by simp
  have hq2 : quotient23.hom (2 : ZMod 6) = (0 : ZMod 2) := by
    rw [show (2 : ZMod 6) = ((2 : ℤ) : ZMod 6) from rfl, quotient23_coe]
    decide
  rw [hk, map_zsmul, map_zsmul, inclusion23_one, hq2, smul_zero])

private theorem row23_shortExact : row23.ShortExact where
  exact := by
    rw [row23.exact_iff_of_hasForget]
    change ∀ x : ZMod 6, quotient23.hom x = 0 → ∃ y : ZMod 3, inclusion23.hom y = x
    intro x hx
    fin_cases x
    · exact ⟨0, inclusion23.hom.map_zero⟩
    · have h : quotient23.hom (1 : ZMod 6) = (1 : ZMod 2) := by
        simpa only [Int.cast_one] using quotient23_coe 1
      exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (h.symm.trans hx))
    · exact ⟨1, inclusion23_one⟩
    · have h : quotient23.hom (3 : ZMod 6) = (1 : ZMod 2) := by
        rw [show (3 : ZMod 6) = ((3 : ℤ) : ZMod 6) from rfl, quotient23_coe]
        decide
      exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (h.symm.trans hx))
    · exact ⟨2, inclusion23_two⟩
    · have h : quotient23.hom (5 : ZMod 6) = (1 : ZMod 2) := by
        rw [show (5 : ZMod 6) = ((5 : ℤ) : ZMod 6) from rfl, quotient23_coe]
        decide
      exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) (h.symm.trans hx))
  mono_f := inclusion23_mono
  epi_g := quotient23_epi

private def coprimeClass : Abelian.Ext.{0} Two Three 1 := row23_shortExact.extClass

private def I₂ : Ideal ℤ := Ideal.span ({2} : Set ℤ)
private def I₃ : Ideal ℤ := Ideal.span ({3} : Set ℤ)

private theorem span_nat_le_end_annihilator {A : C} {k : ℕ} (hA : IsKilledBy A k) :
    Ideal.span ({(k : ℤ)} : Set ℤ) ≤ Module.annihilator ℤ (A ⟶ A) := by
  apply Ideal.span_le.mpr
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  apply Module.mem_annihilator.mpr
  intro f
  simpa only [Nat.cast_smul_eq_nsmul] using hA.nsmul_hom_source f

private theorem I₂_le : I₂ ≤ Module.annihilator ℤ (Two ⟶ Two) :=
  span_nat_le_end_annihilator two_killed

private theorem I₃_le : I₃ ≤ Module.annihilator ℤ (Three ⟶ Three) :=
  span_nat_le_end_annihilator three_killed

private theorem endpoint_ideals_coprime : I₂ ⊔ I₃ = ⊤ := by
  apply (Ideal.eq_top_iff_one (I₂ ⊔ I₃)).mpr
  have h2 : (2 : ℤ) ∈ I₂ ⊔ I₃ :=
    Ideal.mem_sup_left (Ideal.subset_span (by simp only [Set.mem_singleton_iff]))
  have h3 : (3 : ℤ) ∈ I₂ ⊔ I₃ :=
    Ideal.mem_sup_right (Ideal.subset_span (by simp only [Set.mem_singleton_iff]))
  have h1 := (I₂ ⊔ I₃).sub_mem h3 h2
  norm_num at h1
  exact h1

example : noncoprimeClass ≠ 0 := noncoprimeClass_ne_zero

example : (I₂ ⊔ I₂) ≠ ⊤ := by
  intro h
  haveI : Subsingleton (Abelian.Ext.{0} Two Two 1) :=
    Abelian.Ext.subsingleton_of_endpoint_ideals_sup_eq_top I₂ I₂ I₂_le I₂_le h 1
  exact noncoprimeClass_ne_zero (Subsingleton.elim _ _)

example : (2 : ℕ) • noncoprimeClass = 0 := by
  have h2 : (2 : ℤ) ∈ Module.annihilator ℤ (Two ⟶ Two) :=
    I₂_le (Ideal.subset_span (by simp only [Set.mem_singleton_iff]))
  let extModule : Module ℤ (Abelian.Ext.{0} Two Two 1) :=
    Abelian.Ext.instModule (R := ℤ) (X := Two) (Y := Two) (n := 1)
  have hExt : (2 : ℤ) ∈ @Module.annihilator _ _ _ _ extModule :=
    Abelian.Ext.end_annihilators_sup_le (R := ℤ) Two Two 1 (Ideal.mem_sup_left h2)
  have hx := (@Module.mem_annihilator _ _ _ _ extModule).mp hExt noncoprimeClass
  exact (@Nat.cast_smul_eq_nsmul _ _ _ _ extModule 2 noncoprimeClass).symm.trans hx

example : coprimeClass = 0 := by
  haveI : Subsingleton (Abelian.Ext.{0} Two Three 1) :=
    Abelian.Ext.subsingleton_of_endpoint_ideals_sup_eq_top I₂ I₃ I₂_le I₃_le
      endpoint_ideals_coprime 1
  exact Subsingleton.elim _ _

example (n : ℕ) (x : Abelian.Ext.{0} Two Three n) : x = 0 := by
  haveI : Subsingleton (Abelian.Ext.{0} Two Three n) :=
    Abelian.Ext.subsingleton_of_endpoint_ideals_sup_eq_top I₂ I₃ I₂_le I₃_le
      endpoint_ideals_coprime n
  exact Subsingleton.elim _ _

end MathlibExtTest.ExtEndpointAnnihilators
