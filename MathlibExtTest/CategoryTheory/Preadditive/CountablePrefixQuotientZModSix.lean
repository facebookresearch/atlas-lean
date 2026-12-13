/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.CountablePrefixQuotient
public import MathlibExtTest.Algebra.Homology.TriangularZModSixCoefficients

/-!
# Original integer classes in native finite-prefix quotients

The cokernel of the kernel of the three-coordinate projection identifies
with the original finite product of copies of ℤ/6. Original infinite
inputs with different tails have the same quotient class. The computed
triangular quotient isomorphism reads 1, 5, 3 on the inverse of the
all-ones input. Multiplication by two reads 2, 4, 0 and kills a nonzero
quotient input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CountablePrefixQuotientZModSix

open CountableTriangularZModSix TriangularZModSixPrefix TriangularZModSixCoefficients

private abbrev C := ModuleCat.{0} ℤ
private abbrev F : C := ∏ᶜ (fun k : Fin 3 => family k.val)
private abbrev projection : P ⟶ F := Pi.finitePrefixProjection 3 family
private abbrev quotient : C := cokernel (kernel.ι projection)
private abbrev reader : quotient ≅ F := Pi.finitePrefixQuotientIso 3 family
private abbrev π : P ⟶ quotient := cokernel.π (kernel.ι projection)
private abbrev block := Pi.lowerTriangularFinitePrefixIso family family diagonal lowerEntry 3
private abbrev quotientIso : quotient ≅ quotient :=
  Pi.lowerTriangularPrefixQuotientIso family family diagonal lowerEntry 3

private def originalClass : integers ⟶ quotient := allOnes ≫ π
private def changedTailClass : integers ⟶ quotient := firstThreeOnes ≫ π

private theorem originalClass_reader : originalClass ≫ reader.hom = finiteOnes := by
  rw [originalClass, Category.assoc, Pi.finitePrefixQuotientIso_π_hom]
  exact allOnes_prefix_eq_finite

private theorem same_class_different_tail : originalClass = changedTailClass := by
  apply (cancel_mono reader.hom).1
  simp only [originalClass, changedTailClass, Category.assoc,
    Pi.finitePrefixQuotientIso_π_hom]
  exact same_prefix

private theorem originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  have hF : finiteOnes = 0 := by
    rw [← originalClass_reader, h, zero_comp]
  have h0 := congrArg (fun f : integers ⟶ F =>
    (f ≫ Pi.π (fun k : Fin 3 => family k.val) ⟨0, by decide⟩) (1 : ℤ)) hF
  simp only [finiteOnes, Pi.lift_comp_π, zero_comp] at h0
  rw [unitCoefficient_apply] at h0
  exact (by decide : (1 : ZMod 6) ≠ 0) h0

private theorem quotientIso_inverse_reader :
    quotientIso.inv ≫ reader.hom = reader.hom ≫ block.inv := by
  simp only [quotientIso, Pi.lowerTriangularPrefixQuotientIso, Iso.trans_inv,
    Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def inverseClass : quotient := quotientIso.inv (originalClass (1 : ℤ))

private theorem inverseClass_reader : reader.hom inverseClass = finiteInverseInput := by
  have h := congrArg (fun f : quotient ⟶ F => f (originalClass (1 : ℤ)))
    quotientIso_inverse_reader
  change reader.hom inverseClass = block.inv (reader.hom (originalClass (1 : ℤ))) at h
  have hInput := congrArg (fun f : integers ⟶ F => f (1 : ℤ)) originalClass_reader
  exact h.trans (congrArg (fun x : F => block.inv x) hInput)

private theorem inverseClass_coordinates :
    Pi.π (fun k : Fin 3 => family k.val) ⟨0, by decide⟩ (reader.hom inverseClass) = 1 ∧
    Pi.π (fun k : Fin 3 => family k.val) ⟨1, by decide⟩ (reader.hom inverseClass) = 5 ∧
    Pi.π (fun k : Fin 3 => family k.val) ⟨2, by decide⟩ (reader.hom inverseClass) = 3 := by
  rw [inverseClass_reader]
  exact finiteInverseInput_coordinates

private def quotientScalarTwo : quotient ⟶ quotient :=
  reader.hom ≫ scalarTwo ≫ reader.inv

private theorem quotientScalarTwo_reader :
    quotientScalarTwo ≫ reader.hom = reader.hom ≫ scalarTwo := by
  simp only [quotientScalarTwo, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def doubledInverseClass : quotient := quotientScalarTwo inverseClass

private theorem doubledInverseClass_reader :
    reader.hom doubledInverseClass = scalarTwo finiteInverseInput := by
  have h := congrArg (fun f : quotient ⟶ F => f inverseClass) quotientScalarTwo_reader
  change reader.hom doubledInverseClass = scalarTwo (reader.hom inverseClass) at h
  exact h.trans (congrArg (fun x : F => scalarTwo x) inverseClass_reader)

private theorem doubledInverseClass_coordinates :
    Pi.π (fun k : Fin 3 => family k.val) ⟨0, by decide⟩
        (reader.hom doubledInverseClass) = 2 ∧
    Pi.π (fun k : Fin 3 => family k.val) ⟨1, by decide⟩
        (reader.hom doubledInverseClass) = 4 ∧
    Pi.π (fun k : Fin 3 => family k.val) ⟨2, by decide⟩
        (reader.hom doubledInverseClass) = 0 := by
  rw [doubledInverseClass_reader, ← doubledInverseInput_eq]
  exact doubledInverseInput_coordinates

private def killedQuotientInput : integers ⟶ quotient := killedInput ≫ reader.inv

private theorem killedQuotientInput_ne_zero : killedQuotientInput ≠ 0 := by
  intro h
  apply killedInput_ne_zero
  have h' := congrArg (fun f : integers ⟶ quotient => f ≫ reader.hom) h
  simpa only [killedQuotientInput, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, zero_comp] using h'

private theorem killedQuotientInput_scalarTwo_zero :
    killedQuotientInput ≫ quotientScalarTwo = 0 := by
  simp only [killedQuotientInput, quotientScalarTwo, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, killedInput_scalarTwo_zero, zero_comp]

private theorem quotientScalarTwo_not_mono : ¬ Mono quotientScalarTwo := by
  intro h
  letI := h
  exact killedQuotientInput_ne_zero ((cancel_mono quotientScalarTwo).mp
    (by simpa only [zero_comp] using killedQuotientInput_scalarTwo_zero))

private theorem quotientScalarTwo_not_isIso : ¬ IsIso quotientScalarTwo := by
  intro h
  letI := h
  exact quotientScalarTwo_not_mono inferInstance

end MathlibExtTest.CountablePrefixQuotientZModSix
