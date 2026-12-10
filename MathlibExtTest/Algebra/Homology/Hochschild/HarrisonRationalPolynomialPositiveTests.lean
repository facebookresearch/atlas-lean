/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricHarrisonDegreeOne
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import MathlibExt.LinearAlgebra.TensorPower.ShuffleCuts
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# A rational polynomial class through the actual proper projection

For `A = ℚ[X]`, the degree-one word `1 ⊗ X` defines an actual Hochschild class.
Its image under the proper-shuffle projection maps to `1 ⊗ dX` through the
proved Kähler comparison. The native polynomial derivation detects one, so
both the Hochschild class and its proper image are nonzero.

The unrestricted `(n,0)` cut is separately checked to have full image. Such
zero-block cuts are excluded from the proper relation module. No cyclic
degree-one nonvanishing claim is made for `ℚ[X]`.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HarrisonRationalPolynomialPositive

private abbrev A := Polynomial ℚ
private abbrev K := algebraRawComplex ℚ A A
private abbrev P := algebraPositiveQuotientComplex ℚ A A

private def word : K.X 1 :=
  (1 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (Polynomial.X : A))

private theorem word_cycle : (K.sc 1).g word = 0 := by
  have hd : K.d 1 0 = 0 := by
    rw [show K.d 1 0 = algebraRawDifferential ℚ A A 0 from
      ChainComplex.of_d
        (fun n => ModuleCat.of A (A ⊗[ℚ] TensorPower ℚ n A))
        (algebraRawDifferential ℚ A A) 0]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change ((ModuleCat.Algebra.Hochschild.Symmetric.chainComplex ℚ A A).d 1 0).hom t = 0
    rw [ModuleCat.Algebra.Hochschild.Symmetric.boundary_one_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply]
  have hg : (K.sc 1).g = 0 := by
    change K.dFrom 1 = 0
    rw [K.dFrom_eq (show (ComplexShape.down ℕ).Rel 1 0 from rfl), hd, zero_comp]
  rw [hg]
  rfl

private def hhX : K.homology 1 :=
  HomologicalComplex.moduleCatCycleClass K 1 word word_cycle

private def projection : K ⟶ P := algebraRawPositiveProjection ℚ A A

private def properX : P.homology 1 :=
  HomologicalComplex.homologyMap projection 1 hhX

private theorem properX_class :
    properX = (algebraPositiveHomologyOneClass ℚ A A).hom
      ((algebraPositiveRelations ℚ A A 1).mkQ word) := by
  have hn := HomologicalComplex.moduleCatCycleClass_naturality projection 1 word word_cycle
  have hp : projection.f 1 word = (algebraPositiveRelations ℚ A A 1).mkQ word := rfl
  have hg : (P.sc 1).g = 0 := algebraPositiveOneShortComplex_g ℚ A A
  have hf : (𝟙 (P.X 1)) ≫ (P.sc 1).g = 0 := by rw [Category.id_comp, hg]
  have hc := HomologicalComplex.moduleCatCycleClass_liftCycles P 1 (𝟙 (P.X 1)) hf
    ((algebraPositiveRelations ℚ A A 1).mkQ word)
  change HomologicalComplex.moduleCatCycleClass P 1
      ((algebraPositiveRelations ℚ A A 1).mkQ word) _ =
    (algebraPositiveHomologyOneClass ℚ A A).hom
      ((algebraPositiveRelations ℚ A A 1).mkQ word) at hc
  change properX = HomologicalComplex.moduleCatCycleClass P 1 (projection.f 1 word) _ at hn
  rw [hp] at hn
  exact hn.trans hc

private def formRead : A ⊗[A] KaehlerDifferential ℚ A →ₗ[A] A :=
  (Polynomial.mkDerivation ℚ (1 : A)).liftKaehlerDifferential.comp
    (TensorProduct.lid A (KaehlerDifferential ℚ A)).toLinearMap

private theorem formRead_dX :
    formRead ((1 : A) ⊗ₜ[A] KaehlerDifferential.D ℚ A (Polynomial.X : A)) = 1 := by
  simp only [formRead, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D,
    Polynomial.mkDerivation_X]

private theorem properX_to_dX :
    algebraPositiveHomologyOneEquivKaehler ℚ A A properX =
      (1 : A) ⊗ₜ[A] KaehlerDifferential.D ℚ A (Polynomial.X : A) := by
  rw [properX_class]
  exact algebraPositiveHomologyOneEquivKaehler_class_tprod ℚ A A
    (1 : A) (fun _ : Fin 1 => (Polynomial.X : A))

/-- The actual HH₁ projection and Kähler comparison detect the unit differential,
so the source HH₁ class and its proper image are both nonzero. -/
example :
    HomologicalComplex.homologyMap projection 1 hhX = properX ∧
    formRead (algebraPositiveHomologyOneEquivKaehler ℚ A A properX) = 1 ∧
    properX ≠ 0 ∧ hhX ≠ 0 := by
  have hread : formRead (algebraPositiveHomologyOneEquivKaehler ℚ A A properX) = 1 :=
    (congrArg formRead properX_to_dX).trans formRead_dX
  have hp : properX ≠ 0 := by
    intro hz
    rw [hz, map_zero, map_zero] at hread
    exact one_ne_zero hread.symm
  refine ⟨rfl, hread, hp, ?_⟩
  intro hz
  apply hp
  change HomologicalComplex.homologyMap projection 1 hhX = 0
  rw [hz]
  exact map_zero _

/-- The proper relation module has no degree-one generators. -/
example : algebraPositiveRelations ℚ A A 1 = ⊥ :=
  algebraPositiveRelations_low ℚ A A 1 (by decide)

/-- Allowing the unrestricted zero-right cut as a relation would kill the
whole tensor term, since its actual shuffle operator has full image. -/
example (n : ℕ) :
    LinearMap.range (TensorPower.shuffleCutEnd (k := ℚ) (V := A)
      (TensorPower.rightUnitDegreeCut n)) = ⊤ := by
  rw [TensorPower.shuffleCutEnd_right_unit]
  exact LinearMap.range_id

end MathlibExtTest.Algebra.Homology.HarrisonRationalPolynomialPositive
