/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.IntegralSixTensor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Native homology of ℤ —×6→ ℤ

The original cochain complex has H⁰=0 by injectivity of ×6. Integer cast
is its actual degree-one cokernel, so native short-complex homology
gives H¹≅ℤ/6. Both statements concern this concrete complex in degrees
zero and one, with the original differential and quotient.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.IntegralSixTwoTerm

open ModuleCat.IntegralSixTensor
local notation "MC" => ModuleCat.{0} ℤ
local notation "c" => ComplexShape.up ℕ

def quotientSix : integers ⟶ residues :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod 6)).toIntLinearMap)

theorem multiplySix_quotientSix : multiplySix ≫ quotientSix = 0 := by
  ext z
  change ((z * 6 : ℤ) : ZMod 6) = 0
  simp

instance quotientSix_epi : Epi quotientSix :=
  (ModuleCat.epi_iff_surjective _).mpr (ZMod.intCast_surjective (n := 6))

/-- Integer cast has the native universal cokernel property for ×6. -/
def quotientSix_isCokernel : IsColimit (CokernelCofork.ofπ quotientSix multiplySix_quotientSix) :=
  CokernelCofork.IsColimit.ofπ' _ _ (by
    intro A k hk
    let f : ℤ →+ A := {
      toFun := fun z => k z
      map_zero' := map_zero k
      map_add' := fun x y => map_add k x y }
    have h6 : f (6 : ℤ) = 0 := by
      have h := congrArg (fun g : integers ⟶ A => g (1 : ℤ)) hk
      change k (6 : ℤ) = 0 at h
      exact h
    refine ⟨ModuleCat.ofHom ((ZMod.lift 6 ⟨f, h6⟩).toIntLinearMap), ?_⟩
    ext z
    change ZMod.lift 6 ⟨f, h6⟩ (z : ZMod 6) = k z
    exact ZMod.lift_coe _ _ _)

def shortComplex : ShortComplex MC := ShortComplex.mk multiplySix (0 : integers ⟶ 0) comp_zero

private def homologyData : shortComplex.HomologyData :=
  ShortComplex.HomologyData.ofIsColimitCokernelCofork shortComplex rfl
    (CokernelCofork.ofπ quotientSix multiplySix_quotientSix) quotientSix_isCokernel

def shortComplexHomologyIso : shortComplex.homology ≅ residues := homologyData.left.homologyIso

private def objects (n : ℕ) : MC := if n = 0 ∨ n = 1 then integers else 0
private def differential (n : ℕ) : objects n ⟶ objects (n + 1) := by
  by_cases hn : n = 0
  · subst n
    simpa only [objects, zero_add, if_pos (Or.inl rfl), if_pos (Or.inr rfl)] using multiplySix
  · exact 0

/-- The original native two-term cochain complex, with differential ×6. -/
def complex : CochainComplex MC ℕ := CochainComplex.of objects differential (by
  intro n
  by_cases hn : n = 0
  · subst n
    simp [differential]
  · simp [differential, hn])

theorem complex_X_zero : complex.X 0 = integers := by simp [complex, objects]
theorem complex_X_one : complex.X 1 = integers := by simp [complex, objects]
theorem complex_d01 : complex.d 0 1 = multiplySix := by
  simp [complex, CochainComplex.of.d, differential]
theorem complex_d12 : complex.d 1 2 = 0 := by
  simp [complex, CochainComplex.of.d, differential]

theorem sc_zero_f : (complex.sc 0).f = 0 := by
  have hp : c.prev (0 : ℕ) = 0 := c.prev_eq_self 0 (by
    change ¬ (c.prev (0 : ℕ) + 1 = 0)
    omega)
  change complex.d (c.prev 0) 0 = 0
  rw [hp]
  exact complex.shape 0 0 (by decide)

theorem sc_one_g : (complex.sc 1).g = 0 := by
  change complex.d 1 (c.next 1) = 0
  rw [c.next_eq' (show c.Rel 1 2 from rfl)]
  exact complex_d12

/-- Degree zero vanishes in the original complex because the original ×6 is mono. -/
theorem homologyZero_isZero : IsZero (complex.homology 0) := by
  let S := complex.sc' 0 0 1
  have hf : S.f = 0 := complex.shape 0 0 (by decide)
  letI : Mono S.g := by change Mono multiplySix; infer_instance
  have hS : IsZero S.homology := (S.exact_iff_isZero_homology).mp
    ((S.exact_iff_mono hf).mpr inferInstance)
  have hp : c.prev (0 : ℕ) = 0 := c.prev_eq_self 0 (by
    change ¬ (c.prev (0 : ℕ) + 1 = 0)
    omega)
  exact hS.of_iso (complex.homologyIsoSc' 0 0 1 hp (c.next_eq' rfl))

/-- Native homology uses the actual quotient in degree one. -/
def homologyOneIso : complex.homology 1 ≅ residues :=
  complex.homologyIsoSc' 0 1 2 (c.prev_eq' rfl) (c.next_eq' rfl) ≪≫ shortComplexHomologyIso

def oneClass : complex.homology 1 := homologyOneIso.inv (1 : ZMod 6)

theorem oneClass_coordinate : homologyOneIso.hom oneClass = (1 : ZMod 6) :=
  congrArg (fun f : residues ⟶ residues => f (1 : ZMod 6)) homologyOneIso.inv_hom_id

theorem oneClass_ne_zero : oneClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : complex.homology 1 => homologyOneIso.hom x) h
  rw [oneClass_coordinate, map_zero] at hv
  norm_num at hv

end HomologicalComplex.IntegralSixTwoTerm
