/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicExt
public import MathlibExt.CategoryTheory.Abelian.Projective.TailCocycleProducts

/-!
# The actual signed Yoneda unit of a rank-one periodic resolution

Original term charts and alternating integer units give a native degree-one
cocycle of the original resolution. Its Yoneda class is the original
augmented free term. Higher composition retains the original coefficient
cycle with the native alternating sign.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable [HasExt.{w} (ModuleCat.{u} R)]
variable {A : ModuleCat.{u} R} (P : ProjectiveResolution A)
variable (a : R) (e : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (he : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (e n).hom =
  (e (n + 1)).hom ≫ scalarMap a)

/-- The actual alternating integer unit on the original free term. -/
def unitCell (n : ℕ) : regular R ⟶ regular R := (n : ℤ).negOnePow • 𝟙 (regular R)

theorem unitCell_succ (n : ℕ) : unitCell (R := R) (n + 1) = -unitCell n := by
  simp only [unitCell, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega,
    Int.negOnePow_succ, Units.neg_smul]

theorem unitCell_anti (n : ℕ) :
    unitCell (n + 1) ≫ scalarMap a + scalarMap a ≫ unitCell n = 0 := by
  have hc : scalarMap a ≫ unitCell n = unitCell n ≫ scalarMap a := by
    simp only [unitCell, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.comp_id, Category.id_comp]
  rw [unitCell_succ, Preadditive.neg_comp, hc]
  exact neg_add_cancel _

/-- Original signed free-term maps, with the native source grade retained. -/
def unitFamily (n : ℕ) : P.complex.X (1 + n) ⟶ P.complex.X n :=
  (e (1 + n)).hom ≫ unitCell n ≫ (e n).inv

/-- The original term differential equations earn every signed square of the native lift. -/
theorem unitFamily_condition (n : ℕ) :
    unitFamily P e (n + 1) ≫ P.complex.d (n + 1) n +
      (2 : ℤ).negOnePow •
        (P.complex.d (1 + (n + 1)) (1 + n) ≫ unitFamily P e n) = 0 := by
  have h₂ : (2 : ℤ).negOnePow = 1 := Int.negOnePow_even 2 ⟨1, rfl⟩
  rw [h₂, one_smul]
  have hF : (unitFamily P e (n + 1) ≫ P.complex.d (n + 1) n) ≫ (e n).hom =
      (e (1 + (n + 1))).hom ≫ (unitCell (n + 1) ≫ scalarMap a) := by
    dsimp only [unitFamily]
    rw [Category.assoc, he n]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hG : (P.complex.d (1 + (n + 1)) (1 + n) ≫ unitFamily P e n) ≫ (e n).hom =
      (e (1 + (n + 1))).hom ≫ (scalarMap a ≫ unitCell n) := by
    dsimp only [unitFamily]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, he (1 + n), Category.assoc]
  apply (cancel_mono (e n).hom).1
  rw [zero_comp, Preadditive.add_comp, hF, hG, ← Preadditive.comp_add,
    unitCell_anti, comp_zero]

/-- The actual signed source cocycle is built by the native graded-lift constructor. -/
def unitCocycle : CochainComplex.HomComplex.Cocycle P.cochainComplex P.cochainComplex 1 :=
  P.tailCocycle P 1 (unitFamily P e) (unitFamily_condition P a e he)

/-- The higher Yoneda unit is read through the original native augmentation. -/
def yonedaUnit : Ext.{w} A A 1 :=
  P.tailExtClass P 1 (unitFamily P e) (unitFamily_condition P a e he)

theorem unitTerm_closed :
    P.complex.d 2 1 ≫ ((e 1).hom ≫ quotient P e) = 0 := by
  rw [← Category.assoc, he 1, Category.assoc, scalarMap_quotient, comp_zero]

/-- The original degree-one augmentation term is the native Ext representative of the unit. -/
theorem yonedaUnit_eq_extMk : yonedaUnit P a e he =
    P.extMk ((e 1).hom ≫ quotient P e) 2 rfl (unitTerm_closed P a e he) := by
  have hrep : unitFamily P e 0 ≫ P.π.f 0 = (e 1).hom ≫ quotient P e := by
    simp only [unitFamily, unitCell, Nat.add_zero, Int.negOnePow_zero, one_smul,
      Category.id_comp, Category.assoc, quotient]
  have h := P.tailExtClass_eq_extMk P 1 (unitFamily P e) (unitFamily_condition P a e he)
  rw [hrep] at h
  simpa only [yonedaUnit] using h

/-- The unit is the original quotient-unit coefficient class, before any product. -/
theorem yonedaUnit_eq_positiveClass : yonedaUnit P a e he =
    positiveClass P a e he A 0
      ⟨quotient P e (1 : R), scalar_quotient_zero P a e he (quotient P e (1 : R))⟩ := by
  have hrep : unitFamily P e 0 ≫ P.π.f 0 =
      (e 1).hom ≫ freeMap A (quotient P e (1 : R)) := by
    simp only [unitFamily, unitCell, Nat.add_zero, Int.negOnePow_zero, one_smul,
      Category.id_comp, Category.assoc]
    change (e 1).hom ≫ quotient P e = (e 1).hom ≫ freeMap A (quotient P e (1 : R))
    exact congrArg (fun f => (e 1).hom ≫ f) (freeMap_eq A (quotient P e))
  have h := P.tailExtClass_eq_extMk P 1 (unitFamily P e) (unitFamily_condition P a e he)
  rw [hrep] at h
  simpa only [yonedaUnit, positiveClass] using h

/-- The native higher product has the actual alternating coefficient sign. -/
theorem yonedaUnit_comp_positiveClass (M : ModuleCat.{u} R) (n : ℕ) (x : cycles a M) :
    (yonedaUnit P a e he).comp (positiveClass P a e he M n x)
      (show 1 + (n + 1) = n + 2 by omega) =
        positiveClass P a e he M (n + 1) ((n + 1 : ℤ).negOnePow • x) := by
  let s : ℤˣ := (n + 1 : ℤ).negOnePow
  have hidx : 1 + (n + 1) = n + 2 := by omega
  have hrep : (P.complex.XIsoOfEq hidx.symm).hom ≫ unitFamily P e (n + 1) ≫
      ((e (n + 1)).hom ≫ freeMap M x.val) =
        (e (n + 2)).hom ≫ freeMap M (s • x.val) := by
    simp only [unitFamily, unitCell, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, chart_cast P e, Category.assoc,
      Linear.units_smul_comp, Category.id_comp, ← freeMap_units_smul]
  have h := P.tailExtClass_comp_extMk_of_eq P 1 (unitFamily P e)
    (unitFamily_condition P a e he) (n + 1) (n + 2) hidx
    ((e (n + 1)).hom ≫ freeMap M x.val)
    (term_closed P a e he M (n + 1) x.val x.property)
  simpa only [yonedaUnit, positiveClass, hrep, s, cycles_units_smul_val] using h

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
