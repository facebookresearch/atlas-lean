/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.TorsionHomLeftExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Native homology of the integral two-term multiplication complex

The integer cast to ZMod 2 is the actual cokernel of multiplication by
two. Native cokernel universality and native short-complex homology data
give H¹(ℤ --×2→ ℤ) ≅ ZMod 2. The original ring cast and the original
two-term differential are retained in this chart.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.IntegralTwoTerm

open ModuleCat.TorsionHomLeftExact
local notation "MC" => ModuleCat.{0} ℤ
local notation "c" => ComplexShape.up ℕ

/-- The original integer multiplication-by-two morphism. -/
def multiplyTwo : integers ⟶ integers := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ 2)

/-- The original integer quotient morphism. -/
def quotientTwo : integers ⟶ torsion :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod 2)).toIntLinearMap)

theorem multiplyTwo_quotientTwo : multiplyTwo ≫ quotientTwo = 0 := by
  ext z
  change ((z * 2 : ℤ) : ZMod 2) = 0
  simp

instance quotientTwo_epi : Epi quotientTwo :=
  (ModuleCat.epi_iff_surjective _).mpr (ZMod.intCast_surjective (n := 2))

/-- The original quotient is a native cokernel, proved by the universal ZMod lift. -/
def quotientTwo_isCokernel : IsColimit (CokernelCofork.ofπ quotientTwo multiplyTwo_quotientTwo) :=
  CokernelCofork.IsColimit.ofπ' _ _ (by
    intro A k hk
    let f : ℤ →+ A := {
      toFun := fun z => k z
      map_zero' := map_zero k
      map_add' := fun x y => map_add k x y }
    have h2 : f (2 : ℤ) = 0 := by
      have h := congrArg (fun g : integers ⟶ A => g (1 : ℤ)) hk
      change k (2 : ℤ) = 0 at h
      exact h
    refine ⟨ModuleCat.ofHom ((ZMod.lift 2 ⟨f, h2⟩).toIntLinearMap), ?_⟩
    ext z
    change ZMod.lift 2 ⟨f, h2⟩ (z : ZMod 2) = k z
    exact ZMod.lift_coe _ _ _)

/-- The original short complex defining the two-term first homology. -/
def shortComplex : ShortComplex MC := ShortComplex.mk multiplyTwo (0 : integers ⟶ 0) comp_zero

private def homologyData : shortComplex.HomologyData :=
  ShortComplex.HomologyData.ofIsColimitCokernelCofork shortComplex rfl
    (CokernelCofork.ofπ quotientTwo multiplyTwo_quotientTwo) quotientTwo_isCokernel

/-- Native short-complex homology uses the original quotient cokernel chart. -/
def shortComplexHomologyIso : shortComplex.homology ≅ torsion := homologyData.left.homologyIso

private def objects (n : ℕ) : MC := if n = 0 ∨ n = 1 then integers else 0
private def differential (n : ℕ) : objects n ⟶ objects (n + 1) := by
  by_cases hn : n = 0
  · subst n
    simpa only [objects, zero_add, if_pos (Or.inl rfl), if_pos (Or.inr rfl)] using multiplyTwo
  · exact 0

/-- The original native two-term cochain complex, with differential multiplication by two. -/
def complex : CochainComplex MC ℕ := CochainComplex.of objects differential (by
  intro n
  by_cases hn : n = 0
  · subst n
    simp [differential]
  · simp [differential, hn])

theorem complex_X_zero : complex.X 0 = integers := by simp [complex, objects]
theorem complex_X_one : complex.X 1 = integers := by simp [complex, objects]
theorem complex_d01 : complex.d 0 1 = multiplyTwo := by simp [complex, CochainComplex.of.d, differential]
theorem complex_d12 : complex.d 1 2 = 0 := by simp [complex, CochainComplex.of.d, differential]

/-- The actual native complex homology chart in degree one. -/
def homologyOneIso : complex.homology 1 ≅ torsion :=
  complex.homologyIsoSc' 0 1 2 (c.prev_eq' rfl) (c.next_eq' rfl) ≪≫ shortComplexHomologyIso

/-- The original quotient makes this first homology object genuinely nonzero. -/
def oneClass : complex.homology 1 := homologyOneIso.inv (1 : ZMod 2)

theorem oneClass_coordinate : homologyOneIso.hom oneClass = (1 : ZMod 2) := by
  exact congrArg (fun f : torsion ⟶ torsion => f (1 : ZMod 2)) homologyOneIso.inv_hom_id

theorem oneClass_ne_zero : oneClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : complex.homology 1 => homologyOneIso.hom x) h
  rw [oneClass_coordinate, map_zero] at hv
  norm_num at hv

end HomologicalComplex.IntegralTwoTerm
