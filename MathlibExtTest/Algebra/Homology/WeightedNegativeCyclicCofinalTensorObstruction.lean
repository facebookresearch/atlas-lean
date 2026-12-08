/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalTensorCompletion
public import MathlibExtTest.Algebra.Homology.WeightedNegativeCyclicCofinalClients
public import MathlibExtTest.Algebra.Homology.NegativeProductDiagonalObstruction

/-!
# An infinite tensor diagonal after cofinal completion

The coefficient is the direct sum of countably many copies of F₂ over ℤ.
The negative-product diagonal survives the injective cofinal
completion comparison, remains a cycle, and has no preimage under the
completed tensor map. Its coordinate 137 is retained in the quotient
of width 138. The target also retains its nonzero incoming differential.

Every finite tensor column chart and the homotopy limit of these charts
are isomorphisms for this same nonflat coefficient. The completed tensor
map fails surjectivity in degree zero. This is a term-level obstruction;
the target completion comparison itself is a quasi-isomorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.WeightedNegativeCyclicCofinalTensorObstruction

abbrev U := NegativeProductDiagonalObstruction.U
abbrev source := NegativeProductDiagonalObstruction.original
abbrev target := NegativeProductDiagonalObstruction.model
abbrev index := WeightedNegativeCyclicCofinalClients.successorIndex
abbrev A := CofinalColumnLimit.tower target index
abbrev completed := CofinalHomotopyCompletion.holim target index
abbrev targetComparison := CofinalHomotopyCompletion.comparison target index
abbrev tensorComparison := CofinalTensorCompletion.comparison U source target index

def diagonal : completed.X 0 :=
  targetComparison.f 0 NegativeProductDiagonalObstruction.diagonal

def read (n : ℕ) (z : completed.X 0) :
    Fin (n + 1) → NegativeProductDiagonalObstruction.T :=
  (Pi.π (fun k : ℕ => A.obj (op k)) n).f 0
    (CochainComplex.sequentialHomotopyLimitFirst A 0 z)

theorem read_diagonal (n : ℕ) (i : Fin (n + 1)) :
    read n diagonal i = NegativeProductDiagonalObstruction.diagonal i.val := by
  have h := ConcreteCategory.congr_hom
    (CofinalHomotopyCompletion.comparison_first_projection target index 0 n)
      NegativeProductDiagonalObstruction.diagonal
  exact congrArg (fun z => z i) h

theorem diagonal_late_coordinate :
    NegativeProductDiagonalObstruction.first (read 137 diagonal ⟨137, by omega⟩) 137 = 1 := by
  rw [read_diagonal]
  simp [NegativeProductDiagonalObstruction.diagonal]

theorem diagonal_cycle : completed.d 0 1 diagonal = 0 := by
  have h := ConcreteCategory.congr_hom (targetComparison.comm 0 1)
    NegativeProductDiagonalObstruction.diagonal
  change completed.d 0 1 diagonal = targetComparison.f 1
    (NegativeProductDiagonalObstruction.complex.d 0 1
      NegativeProductDiagonalObstruction.diagonal) at h
  rw [NegativeProductDiagonalObstruction.diagonal_cycle] at h
  exact h.trans (map_zero _)

theorem diagonal_nonzero : diagonal ≠ 0 := by
  intro hzero
  have hsource : NegativeProductDiagonalObstruction.diagonal = 0 := by
    apply CofinalHomotopyCompletion.comparison_injective target index 0
    simpa only [diagonal, map_zero] using hzero
  have h := congrArg (fun x => NegativeProductDiagonalObstruction.first (x 0) 0) hsource
  norm_num [NegativeProductDiagonalObstruction.diagonal] at h

/-- The original infinite coefficient-support obstruction survives target completion. -/
theorem diagonal_not_in_range :
    diagonal ∉ LinearMap.range (tensorComparison.f 0).hom := by
  rintro ⟨x, hx⟩
  apply NegativeProductDiagonalObstruction.diagonal_not_in_range
  refine ⟨x, ?_⟩
  apply CofinalHomotopyCompletion.comparison_injective target index 0
  change targetComparison.f 0 (NegativeProductDiagonalObstruction.comparison.f 0 x) =
    targetComparison.f 0 NegativeProductDiagonalObstruction.diagonal
  exact hx

theorem tensorComparison_not_surjective : ¬ Function.Surjective (tensorComparison.f 0) := by
  intro h
  obtain ⟨x, hx⟩ := h diagonal
  exact diagonal_not_in_range ⟨x, hx⟩

def incoming : completed.X 0 :=
  targetComparison.f 0 NegativeProductDiagonalObstruction.initial

theorem incoming_nonzero : completed.d 0 1 incoming ≠ 0 := by
  intro hzero
  have h := ConcreteCategory.congr_hom (targetComparison.comm 0 1)
    NegativeProductDiagonalObstruction.initial
  change completed.d 0 1 incoming = targetComparison.f 1
    (NegativeProductDiagonalObstruction.complex.d 0 1
      NegativeProductDiagonalObstruction.initial) at h
  apply NegativeProductDiagonalObstruction.incoming_nonzero
  apply CofinalHomotopyCompletion.comparison_injective target index 1
  simpa only [map_zero] using h.symm.trans hzero

theorem coefficient_nonflat : ¬ Module.Flat ℤ NegativeProductDiagonalObstruction.M :=
  MathlibExtTest.TensorProduct.NonflatProductDiagonal.coefficient_nonflat

/-- Each finite stage has its tensor isomorphism for this arbitrary coefficient. -/
theorem finite_column_chart_isIso (n : ℕ) :
    IsIso (TensorColumnCoefficients.stageIso U source target (n + 1)).hom :=
  inferInstance

/-- The homotopy limit of the mapped columns is isomorphic to target completion. -/
theorem mapped_column_holim_isIso :
    IsIso (CofinalTensorCompletion.columnHolimMap U source target index) := by
  rw [← CofinalTensorCompletion.columnHolimIso_hom]
  infer_instance

theorem mapped_column_square :
    CofinalFunctorImageCompletion.comparison NegativeProductDiagonalObstruction.F source index ≫
      CofinalTensorCompletion.columnHolimMap U source target index = tensorComparison :=
  CofinalTensorCompletion.image_comparison U source target index

theorem target_completion_quasiIso : QuasiIso targetComparison := inferInstance

/-- The actual target cohomology retains both cofinal Milnor endpoints. -/
theorem target_milnor_shortExact (q : ℤ) :
    (CofinalCompletionMilnor.sequence target index q).ShortExact :=
  CofinalCompletionMilnor.sequence_shortExact target index q

end MathlibExtTest.WeightedNegativeCyclicCofinalTensorObstruction
