/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.GeneratorMatrixMaps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A noninvertible generator matrix with an original signed Koszul image

Over `ZMod 4[X₀,X₁]`, the columns are `(1-X₁)e₀+X₀e₁` and `e₁`. Their variable-functional
values are exactly `X₀` and `X₁`. The matrix is not surjective: evaluation at `(0,1)` kills the
first coordinate of every image and reads one on `e₀`.

The original integer degree-two word is defined before its readers. Integer-to-mod-four
coefficient change followed by this matrix gives an actual native exterior image and signed
differential. Its degree-one monomial coefficient is three, so both the boundary image and
the degree-two image are nonzero. An original nonzero multiple by four is killed instead.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory KoszulComplex

namespace MathlibExtTest.KoszulComplex.NoninvertiblePolynomialGeneratorMatrix

private abbrev A := ZMod 4
private abbrev P := MvPolynomial (Fin 2) A
private abbrev V := Fin 2 →₀ P

private def columns (i : Fin 2) : V :=
  Fin.cases (Finsupp.single 0 (1 - MvPolynomial.X (1 : Fin 2)) +
    Finsupp.single 1 (MvPolynomial.X (0 : Fin 2))) (fun _ => Finsupp.single 1 1) i

private def generatorMatrix : Module.End P V := Finsupp.linearCombination P columns

private def variableFunctional : V →ₗ[P] P := finsuppFunctional P MvPolynomial.X

private def firstVector : V := Finsupp.single 0 1

private def evaluationPoint (i : Fin 2) : A := Fin.cases 0 (fun _ => 1) i

private def evaluate : P →+* A := MvPolynomial.eval₂Hom (RingHom.id A) evaluationPoint

private theorem columns_compatible (i : Fin 2) :
    variableFunctional (columns i) = MvPolynomial.X i := by
  fin_cases i <;>
    simp [variableFunctional, columns, finsuppFunctional,
      Finsupp.linearCombination_single, smul_eq_mul] <;> ring

private theorem first_column_function :
    (Finsupp.lapply (0 : Fin 2) : V →ₗ[P] P) ∘ columns =
      Pi.single (0 : Fin 2) (1 - MvPolynomial.X (1 : Fin 2)) := by
  funext i
  fin_cases i <;> simp [columns, Pi.single_apply, Finsupp.single_apply]

private theorem generatorMatrix_first (v : V) :
    generatorMatrix v 0 = (1 - MvPolynomial.X (1 : Fin 2)) * v 0 := by
  have h := Finsupp.apply_linearCombination P (Finsupp.lapply (0 : Fin 2) : V →ₗ[P] P)
    columns v
  change generatorMatrix v 0 = _ at h
  rw [first_column_function, Finsupp.linearCombination_single_index] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem image_first_evaluation (v : V) : evaluate (generatorMatrix v 0) = 0 := by
  rw [generatorMatrix_first, map_mul, map_sub, map_one]
  have h : evaluate (MvPolynomial.X (1 : Fin 2)) = 1 := by
    change MvPolynomial.eval₂Hom (RingHom.id A) evaluationPoint (MvPolynomial.X 1) = 1
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  rw [h, sub_self, zero_mul]

private def topIndex : Set.powersetCard (Fin 2) 2 :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin 2))

private theorem topEnumeration :
    Set.powersetCard.ofFinEmbEquiv.symm topIndex = OrderEmbedding.refl (Fin 2) :=
  Equiv.symm_apply_apply _ _

private def intFour : ℤ →+* A := Int.castRingHom A

variable (B : Type) [CommRing B]
local notation "PB" => MvPolynomial (Fin 2) B
local notation "VB" => Fin 2 →₀ PB

private def basisVector (i : Fin 2) : VB := Finsupp.single i 1

private def originalTopWord : (polynomialComplex (I := Fin 2) B).X 2 :=
  polynomialExteriorBasis B 2 topIndex

private theorem originalTopWord_ιMulti : originalTopWord B =
    exteriorPower.ιMulti PB 2 (basisVector B) := by
  rw [originalTopWord, polynomialExteriorBasis, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, topEnumeration]
  apply congrArg (exteriorPower.ιMulti PB 2)
  funext i
  rw [Finsupp.coe_basisSingleOne]
  rfl

private def originalBoundary : VB := exteriorPower.oneEquiv PB VB
  (differential PB VB (finsuppFunctional PB MvPolynomial.X) 1 (originalTopWord B))

private theorem originalBoundary_eq : originalBoundary B =
    MvPolynomial.X (0 : Fin 2) • basisVector B 1 -
      MvPolynomial.X (1 : Fin 2) • basisVector B 0 := by
  rw [originalBoundary, originalTopWord_ιMulti, differential_apply_ιMulti, map_sum]
  simp [Fin.sum_univ_two, basisVector, finsuppFunctional, Finsupp.linearCombination_single,
    exteriorPower.oneEquiv_ιMulti, sub_eq_add_neg]

private theorem originalBoundary_first : originalBoundary B 0 = -MvPolynomial.X (1 : Fin 2) := by
  rw [originalBoundary_eq]
  simp [basisVector, Finsupp.single_apply]

private def imageWord : ⋀[P]^2 V :=
  polynomialGeneratorMatrixExteriorMap intFour columns 2 (originalTopWord ℤ)

private def imageBoundary : V := exteriorPower.oneEquiv P V
  (differential P V variableFunctional 1 imageWord)

private theorem imageBoundary_eq : imageBoundary = generatorMatrix (originalBoundary A) := by
  unfold imageBoundary imageWord
  change exteriorPower.oneEquiv P V (differential P V (finsuppFunctional P MvPolynomial.X) 1
    (polynomialGeneratorMatrixExteriorMap intFour columns 2 (originalTopWord ℤ))) = _
  rw [polynomialGeneratorMatrixExteriorMap_differential
    intFour columns MvPolynomial.X columns_compatible]
  rw [polynomialGeneratorMatrixExteriorMap_apply]
  have hφ : polynomialExteriorBaseMap intFour 1
      (differential (MvPolynomial (Fin 2) ℤ) (Fin 2 →₀ MvPolynomial (Fin 2) ℤ)
        (finsuppFunctional (MvPolynomial (Fin 2) ℤ) MvPolynomial.X) 1 (originalTopWord ℤ)) =
      differential P V variableFunctional 1 (originalTopWord A) := by
    rw [polynomialExteriorBaseMap_differential, originalTopWord,
      polynomialExteriorBaseMap_basis]
    rfl
  rw [hφ]
  change exteriorPower.oneEquiv P V
    (exteriorPower.map 1 generatorMatrix (differential P V variableFunctional 1
      (originalTopWord A))) = generatorMatrix
        (exteriorPower.oneEquiv P V (differential P V variableFunctional 1 (originalTopWord A)))
  exact LinearMap.congr_fun (exteriorPower.oneEquiv_naturality generatorMatrix) _

private theorem imageBoundary_first : imageBoundary 0 =
    (1 - MvPolynomial.X (1 : Fin 2)) * -MvPolynomial.X (1 : Fin 2) := by
  rw [imageBoundary_eq, generatorMatrix_first, originalBoundary_first]

private theorem monomial_one_ne_two :
    Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 1 := by
  intro h
  have hv := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  simp only [Finsupp.single_eq_same] at hv
  omega

private theorem imageBoundary_coefficient :
    (imageBoundary 0).coeff (Finsupp.single (1 : Fin 2) 1) = (3 : A) := by
  rw [imageBoundary_first]
  have hp : (1 - MvPolynomial.X (1 : Fin 2)) * -MvPolynomial.X (1 : Fin 2) =
      -MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (1 : Fin 2) ^ 2 := by ring
  rw [hp, MvPolynomial.coeff_add, MvPolynomial.coeff_neg,
    MvPolynomial.coeff_X_same, MvPolynomial.coeff_X_pow]
  rw [if_neg monomial_one_ne_two]

/-- The finite-column matrix has the actual functional compatibility needed by Koszul maps. -/
theorem actual_matrix_functional :
    variableFunctional.comp generatorMatrix = variableFunctional := by
  change (finsuppFunctional P MvPolynomial.X).comp (Finsupp.linearCombination P columns) =
    finsuppFunctional P MvPolynomial.X
  exact polynomialGeneratorMatrix_functional columns MvPolynomial.X columns_compatible

/-- The actual matrix fails surjectivity before any chain-map or exterior decoder is invoked. -/
theorem actual_matrix_not_surjective : ¬ Function.Surjective generatorMatrix := by
  intro h
  obtain ⟨v, hv⟩ := h firstVector
  have hr := congrArg (fun v : V => evaluate (v 0)) hv
  rw [image_first_evaluation] at hr
  change (0 : A) = evaluate 1 at hr
  rw [map_one] at hr
  exact zero_ne_one hr

/-- The actual module endomorphism is noninvertible over the mod-four polynomial ring. -/
theorem actual_matrix_not_isUnit : ¬ IsUnit generatorMatrix := by
  rintro ⟨q, hq⟩
  have hinv : generatorMatrix * q.inv = 1 := by rw [← hq]; exact q.val_inv
  apply actual_matrix_not_surjective
  intro v
  refine ⟨q.inv v, ?_⟩
  have h := LinearMap.congr_fun hinv v
  exact h

/-- The original integer finite word is mapped by the actual mod-four matrix columns. -/
theorem original_matrix_word : imageWord = exteriorPower.ιMulti P 2 columns := by
  have h := polynomialGeneratorMatrixExteriorMap_smul_basis intFour columns 2
    (1 : MvPolynomial (Fin 2) ℤ) topIndex
  simp only [one_smul, map_one, topEnumeration] at h
  change polynomialGeneratorMatrixExteriorMap intFour columns 2
    (polynomialExteriorBasis ℤ 2 topIndex) = _
  exact h

/-- The actual signed boundary image has an independently computed coefficient three. -/
theorem actual_signed_coefficient :
    (imageBoundary 0).coeff (Finsupp.single (1 : Fin 2) 1) = (3 : A) :=
  imageBoundary_coefficient

/-- The actual target boundary image is nonzero. -/
theorem actual_boundary_nonzero : imageBoundary ≠ 0 := by
  intro h
  have hr := actual_signed_coefficient
  rw [h, Finsupp.zero_apply, MvPolynomial.coeff_zero] at hr
  exact (by decide : (0 : A) ≠ 3) hr

/-- The original matrix exterior image is nonzero. -/
theorem actual_word_nonzero : imageWord ≠ 0 := by
  intro h
  apply actual_boundary_nonzero
  unfold imageBoundary
  rw [h, map_zero, map_zero]

/-- The source multiple is detected before noninjective integer-to-mod-four reduction. -/
theorem original_four_word_nonzero :
    (4 : MvPolynomial (Fin 2) ℤ) • originalTopWord ℤ ≠ 0 := by
  intro h
  have hc := congrArg (fun z =>
    ((polynomialExteriorBasis ℤ 2).repr z topIndex).coeff 0) h
  rw [map_smul, originalTopWord, Module.Basis.repr_self] at hc
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    map_zero, Finsupp.zero_apply, MvPolynomial.coeff_zero] at hc
  norm_num at hc

/-- The same nonzero original multiple is killed by the actual coefficient-and-matrix map. -/
theorem original_four_word_maps_zero :
    polynomialGeneratorMatrixExteriorMap intFour columns 2
      ((4 : MvPolynomial (Fin 2) ℤ) • originalTopWord ℤ) = 0 := by
  rw [map_smulₛₗ]
  have h : MvPolynomial.map intFour (4 : MvPolynomial (Fin 2) ℤ) = 0 := by
    norm_num [intFour]
  rw [h, zero_smul]

/-- The actual coefficient-and-matrix exterior map is not injective. -/
theorem original_coefficient_matrix_not_injective :
    ¬ Function.Injective (polynomialGeneratorMatrixExteriorMap intFour columns 2) := by
  intro h
  have hz : (4 : MvPolynomial (Fin 2) ℤ) • originalTopWord ℤ = 0 := by
    apply h
    rw [original_four_word_maps_zero, map_zero]
  exact original_four_word_nonzero hz

/-- The whole native matrix presentation map exists with the original functional data. -/
theorem original_native_map_component :
    ((polynomialGeneratorMatrixMap.{0, 0, 0, 0, 0} intFour columns MvPolynomial.X
      columns_compatible).f 2).hom (ULift.up (originalTopWord ℤ)) =
        ULift.up imageWord := by
  change ULift.up (exteriorPower.map 2 generatorMatrix
    (polynomialExteriorBaseMap intFour 2 (originalTopWord ℤ))) = _
  rfl

end MathlibExtTest.KoszulComplex.NoninvertiblePolynomialGeneratorMatrix
