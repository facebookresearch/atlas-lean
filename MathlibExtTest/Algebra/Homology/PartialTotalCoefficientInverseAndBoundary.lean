/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalCoefficientNaturality
public import MathlibExtTest.Algebra.Homology.PartialTotalCoefficientSignsAndNonexact

/-!
# Actual finite-stage inverses, boundaries and a nonflat cycle

The original integer cells and the rational tensor inputs are retained.
The forward and inverse comparisons are evaluated on the actual cells,
not an arbitrary equivalent complex. Cut zero cannot contain the column
one generator. A separate integer doubling complex has no nonzero degree
one cycle, while its modulo-two coefficient complex has the independently
constructed nonzero unit cycle. This supplies a raw nonflat countercontrol
without assuming preservation of homology.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open PartialTotalCoefficientValues PartialTotalCoefficientSignsAndNonexact
open scoped TensorProduct

namespace PartialTotalCoefficientInverseAndBoundary

/-- A raw original-stage cell after applying the actual rational coefficient functor. -/
def sourcePartialCell (k : ℕ) (i : Fin (k + 1)) (q n : ℕ)
    (hn : i.1 + q = n) (r : ℚ) :
    ((rationalCoefficients.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (diskBicomplex.partialTotal k)).X n :=
  (rationalCoefficients.map (diskBicomplex.partialTotalComponent k i q n hn)).hom
    (rationalUnit r)

/-- The native forward finite comparison carries the literal tensor cell. -/
theorem finite_forward_on_cell (k : ℕ) (i : Fin (k + 1)) (q n : ℕ)
    (hn : i.1 + q = n) (r : ℚ) :
    ((partialTotalCoefficientIso rationalCoefficients diskBicomplex k).hom.f n).hom
        (sourcePartialCell k i q n hn r) = mappedPartialCell k i q n hn r := by
  have h := partialTotalCoefficientIso_hom_cell rationalCoefficients diskBicomplex
    k i q n hn
  have hv := congrArg (fun f => f.hom (rationalUnit r)) h
  simpa only [ModuleCat.comp_apply, sourcePartialCell, mappedPartialCell] using hv

/-- The native inverse returns the same original-stage tensor cell. -/
theorem finite_inverse_on_cell (k : ℕ) (i : Fin (k + 1)) (q n : ℕ)
    (hn : i.1 + q = n) (r : ℚ) :
    ((partialTotalCoefficientIso rationalCoefficients diskBicomplex k).inv.f n).hom
        (mappedPartialCell k i q n hn r) = sourcePartialCell k i q n hn r := by
  have h := partialTotalCoefficientComparison_cell rationalCoefficients diskBicomplex
    k i q n hn
  rw [← partialTotalCoefficientIso_inv] at h
  have hv := congrArg (fun f => f.hom (rationalUnit r)) h
  simpa only [ModuleCat.comp_apply, sourcePartialCell, mappedPartialCell] using hv

example : ((partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).inv.f 1).hom
    (mappedPartialCell 1 ⟨1, by omega⟩ 0 1 rfl 2) =
    sourcePartialCell 1 ⟨1, by omega⟩ 0 1 rfl 2 :=
  finite_inverse_on_cell 1 ⟨1, by omega⟩ 0 1 rfl 2

example : ((partialTotalCoefficientIso rationalCoefficients diskBicomplex 0).hom.f 1).hom
    (sourcePartialCell 0 ⟨0, by omega⟩ 1 1 rfl 7) =
    mappedPartialCell 0 ⟨0, by omega⟩ 1 1 rfl 7 :=
  finite_forward_on_cell 0 ⟨0, by omega⟩ 1 1 rfl 7

/-- A round trip is checked on the column-one value 2 and its independent readout. -/
example : readPartial 1 1 0 1
    (((partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).hom.f 1).hom
      (((partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).inv.f 1).hom
        (mappedPartialCell 1 ⟨1, by omega⟩ 0 1 rfl 2))) = 2 := by
  rw [finite_inverse_on_cell, finite_forward_on_cell, readPartial_cell]
  norm_num

/-- The other column remains zero in the same actual round trip. -/
example : readPartial 1 0 1 1
    (((partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).hom.f 1).hom
      (((partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).inv.f 1).hom
        (mappedPartialCell 1 ⟨1, by omega⟩ 0 1 rfl 2))) = 0 := by
  rw [finite_inverse_on_cell, finite_forward_on_cell, readPartial_cell]
  norm_num

/-- Cut zero's original inclusion has no column-one coordinate. -/
theorem cutZero_missingColumn : partialCoordinate 0 1 0 1 = 0 := by
  apply total.hom_ext
  intro p q hpq
  by_cases hp : p < 1
  · obtain rfl : p = 0 := by omega
    obtain rfl : q = 1 := by change 0 + q = 1 at hpq; omega
    let e := diskBicomplex.stupidTruncXIso
      (ComplexShape.embeddingDownNatInitialSegment 0)
      (show (ComplexShape.embeddingDownNatInitialSegment 0).f
        (⟨0, by omega⟩ : Fin 1) = 0 from rfl)
    apply (cancel_epi e.inv.f 1).1
    have h := partialTotalComponent_partialCoordinate 0 1 0
      (⟨0, by omega⟩ : Fin 1) 1 1 rfl
    norm_num at h
    unfold partialTotalComponent at h
    dsimp only at h
    simpa only [e, eqToHom_refl, Category.id_comp, Category.comp_id,
      Category.assoc, zero_comp, comp_zero, ite_false, and_false] using h
  · have hz : IsZero (((diskBicomplex.firstStupidTrunc 0).X p).X q) := by
      apply (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).map_isZero
      apply diskBicomplex.isZero_stupidTrunc_X (ComplexShape.embeddingDownNatInitialSegment 0)
      intro a ha
      change a.1 = p at ha
      omega
    exact hz.eq_of_src _ _

/-- The excluded column stays excluded after rational coefficients. -/
theorem cutZero_changed_missingColumn
    (x : rationalCoefficients.obj ((diskBicomplex.partialTotal 0).X 1)) :
    (rationalCoefficients.map (partialCoordinate 0 1 0 1)).hom x = 0 := by
  rw [cutZero_missingColumn, Functor.map_zero]
  rfl

/-- The corresponding full-total generator is genuinely nonzero. -/
example : readTotal 1 0 1
    (((mapBicomplex rationalCoefficients diskBicomplex).ιTotal
      (ComplexShape.down ℕ) 1 0 1 rfl).hom (rationalUnit 2)) = 2 := by
  rw [readTotal_cell]
  norm_num

/-- Bottom's forward completed comparison is the actual map between zero objects. -/
example : (partialTotalEIntCoefficientNatIso rationalCoefficients diskBicomplex).hom.app ⊥ =
    0 := by
  exact (isZero_zero _).eq_of_tgt _ _

/-- A negative cut has the actual zero inverse comparison. -/
example : (partialTotalEIntCoefficientNatIso rationalCoefficients diskBicomplex).inv.app
    ((-1 : ℤ) : EInt) = 0 := by
  rw [partialTotalEIntCoefficientNatIso_inv, partialTotalEIntCoefficientNatTrans_app]
  exact partialTotalEIntCoefficientComparison_coe_of_neg _ _ (-1) (by omega)

/-- At top the inverse is the same native total comparison, rather than a new chart. -/
example : (partialTotalEIntCoefficientNatIso rationalCoefficients diskBicomplex).inv.app ⊤ =
    totalCoefficientComparison rationalCoefficients (ComplexShape.down ℕ) diskBicomplex := by
  rw [partialTotalEIntCoefficientNatIso_inv, partialTotalEIntCoefficientNatTrans_app,
    partialTotalEIntCoefficientComparison_top]

/-- The column-one boundary witness uses the actual native finite-stage
differential and is carried through the genuine inverse comparison. -/
example :
    ((mapBicomplex rationalCoefficients diskBicomplex).partialTotalComponent
        1 (⟨1, by omega⟩ : Fin 2) 1 2 rfl ≫
        ((mapBicomplex rationalCoefficients diskBicomplex).partialTotal 1).d 2 1) ≫
        (partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).inv.f 1 =
      ((mapBicomplex rationalCoefficients diskBicomplex).partialTotalComponent
        1 (⟨1, by omega⟩ : Fin 2) 1 2 rfl ≫
        (partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).inv.f 2) ≫
        rationalCoefficients.map ((diskBicomplex.partialTotal 1).d 2 1) :=
  partialTotalCoefficientIso_inv_boundary rationalCoefficients diskBicomplex 1 2 1 _

/-- The actual coefficient map on a native finite inverse commutes even
without any preservation-of-homology hypothesis. -/
example :
    (mapBicomplex rationalCoefficients diskBicomplex).partialTotalHom
        ((((((2 : ℤ) • 𝟙 rationalCoefficients : rationalCoefficients ⟶ rationalCoefficients).
          mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
            (ComplexShape.down ℕ)).app diskBicomplex)) 1 ≫
        (partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).inv =
      (partialTotalCoefficientIso rationalCoefficients diskBicomplex 1).inv ≫
        (((2 : ℤ) • 𝟙 rationalCoefficients : rationalCoefficients ⟶ rationalCoefficients).
          mapHomologicalComplex (ComplexShape.down ℕ)).app (diskBicomplex.partialTotal 1) :=
  partialTotalCoefficientIso_inv_naturality_coefficient ((2 : ℤ) • 𝟙 rationalCoefficients) diskBicomplex 1

/-- A two-term integer differential is literal multiplication by two. -/
def doublingChain : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun _ => ZModule)
    (fun n => if n = 0 then doubleInt else 0) (by
      intro n
      have hn : n + 1 ≠ 0 := by omega
      simp only [hn, ite_false, zero_comp])

@[simp]
theorem doublingChain_d : doublingChain.d 1 0 = doubleInt := by
  simp only [doublingChain, ChainComplex.of_d, ite_true]

/-- The source has no nonzero degree-one cycle. -/
theorem doublingChain_source_cycle_zero (x : ℤ)
    (hx : (doublingChain.d 1 0).hom x = 0) : x = 0 := by
  rw [doublingChain_d] at hx
  apply doubleInt_injective
  simpa only [LinearMap.map_zero] using hx

/-- The actual mapped chain differential vanishes under nonflat coefficients. -/
theorem doublingChain_changed_d_zero :
    ((modTwoCoefficients.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      doublingChain).d 1 0 = 0 := by
  change modTwoCoefficients.map (doublingChain.d 1 0) = 0
  rw [doublingChain_d, modTwoCoefficients_map_double]

/-- The independently constructed modulo-two unit is an actual new cycle. -/
example : (((modTwoCoefficients.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    doublingChain).d 1 0).hom modTwoUnit = 0 := by
  rw [doublingChain_changed_d_zero]
  rfl

example : modTwoUnit ≠ 0 := modTwoUnit_ne_zero

/-- This cycle cannot be the tensor image of any original integer cycle. -/
theorem nonflat_new_cycle_has_no_source_cycle :
    ¬ ∃ x : ℤ, (doublingChain.d 1 0).hom x = 0 ∧
      (ULift.up ((1 : ZMod 2) ⊗ₜ[ℤ] x) : modTwoCoefficients.obj ZModule) = modTwoUnit := by
  rintro ⟨x, hx, hImage⟩
  obtain rfl := doublingChain_source_cycle_zero x hx
  have hzero : (0 : modTwoCoefficients.obj ZModule) = modTwoUnit := by
    simpa only [TensorProduct.tmul_zero] using hImage
  exact modTwoUnit_ne_zero hzero.symm

end PartialTotalCoefficientInverseAndBoundary
