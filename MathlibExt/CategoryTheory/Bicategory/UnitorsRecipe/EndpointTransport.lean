/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.UnitorsRecipe.Basic
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified

/-! Full congruence of the original unitor recipes at equal selected inputs. -/

@[expose] public section

namespace CategoryTheory.Bicategory

universe w v u

variable {D : Type u} [Bicategory.{w, v} D]

/-- Equal chosen records and one-cells transport the entire inverse naturality square. -/
theorem SpecifiedEquivalence.inverseNaturalityIso_heq {PX QX PY QY : D}
    (eX0 eX1 : SpecifiedEquivalence PX QX) (eY0 eY1 : SpecifiedEquivalence PY QY)
    (p0 p1 : PX ⟶ PY) (q0 q1 : QX ⟶ QY)
    (n0 : p0 ≫ eY0.hom ≅ eX0.hom ≫ q0) (n1 : p1 ≫ eY1.hom ≅ eX1.hom ≫ q1)
    (hX : eX0 = eX1) (hY : eY0 = eY1) (hp : p0 = p1) (hq : q0 = q1) (hN : HEq n0 n1) :
    HEq (SpecifiedEquivalence.inverseNaturalityIso eX0 eY0 p0 q0 n0)
      (SpecifiedEquivalence.inverseNaturalityIso eX1 eY1 p1 q1 n1) := by
  cases hX
  cases hY
  cases hp
  cases hq
  cases eq_of_heq hN
  rfl

/-- Equal chosen equivalences and one-cells transport the whole two-sided triangle mate. -/
theorem unitTriangleMateIso_heq {p q r : D}
    (ER0 ER1 : Equivalence p r) (EL0 EL1 : Equivalence q r)
    (A0 A1 : p ⟶ q)
    (mu0 : ER0.inv ≫ (A0 ≫ EL0.hom) ≅ 𝟙 r)
    (mu1 : ER1.inv ≫ (A1 ≫ EL1.hom) ≅ 𝟙 r)
    (hER : ER0 = ER1) (hEL : EL0 = EL1) (hA : A0 = A1) (hMu : HEq mu0 mu1) :
    HEq (unitTriangleMateIso ER0 EL0 A0 mu0) (unitTriangleMateIso ER1 EL1 A1 mu1) := by
  cases hER
  cases hEL
  cases hA
  cases eq_of_heq hMu
  rfl

/-- Every original record and comparison is retained under full unitor-recipe congruence. -/
theorem unitorsRecipeIso_heq {I J K L : D}
    (EL0 EL1 : Equivalence J I) (ER0 ER1 : Equivalence J I)
    (ERJ0 ERJ1 : Equivalence K J)
    (u0 u1 r0 r1 : K ⟶ J) (l0 l1 : J ⟶ L) (A0 A1 : K ⟶ L) (lJ0 lJ1 : L ⟶ J)
    (nR0 : u0 ≫ ER0.hom ≅ ERJ0.hom ≫ EL0.hom)
    (nR1 : u1 ≫ ER1.hom ≅ ERJ1.hom ≫ EL1.hom)
    (lambda0 : u0 ≅ A0 ≫ lJ0) (lambda1 : u1 ≅ A1 ≫ lJ1)
    (mu0 : A0 ≅ r0 ≫ l0) (mu1 : A1 ≅ r1 ≫ l1)
    (nL0 : l0 ≫ lJ0 ≅ EL0.hom ≫ EL0.inv)
    (nL1 : l1 ≫ lJ1 ≅ EL1.hom ≫ EL1.inv)
    (nRInv0 : ER0.hom ≫ ER0.inv ≅ ERJ0.inv ≫ r0)
    (nRInv1 : ER1.hom ≫ ER1.inv ≅ ERJ1.inv ≫ r1)
    (hEL : EL0 = EL1) (hER : ER0 = ER1) (hERJ : ERJ0 = ERJ1)
    (hu : u0 = u1) (hr : r0 = r1) (hl : l0 = l1) (hA : A0 = A1) (hlJ : lJ0 = lJ1)
    (hnR : HEq nR0 nR1) (hLambda : HEq lambda0 lambda1) (hMu : HEq mu0 mu1)
    (hnL : HEq nL0 nL1) (hnRInv : HEq nRInv0 nRInv1) :
    HEq (unitorsRecipeIso EL0 ER0 ERJ0 u0 r0 l0 A0 lJ0 nR0 lambda0 mu0 nL0 nRInv0)
      (unitorsRecipeIso EL1 ER1 ERJ1 u1 r1 l1 A1 lJ1 nR1 lambda1 mu1 nL1 nRInv1) := by
  cases hEL
  cases hER
  cases hERJ
  cases hu
  cases hr
  cases hl
  cases hA
  cases hlJ
  cases eq_of_heq hnR
  cases eq_of_heq hLambda
  cases eq_of_heq hMu
  cases eq_of_heq hnL
  cases eq_of_heq hnRInv
  rfl

end CategoryTheory.Bicategory
