/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorColumnCoefficients
import MathlibExtTest.LinearAlgebra.TensorProduct.NonflatProductDiagonal
import MathlibExtTest.Algebra.Homology.NegativeCyclicCompletionFixture

/-!
# An actual negative-product obstruction for infinite nonflat coefficients

The coefficient is the infinite direct sum of copies of F₂ over ℤ. The
mapped ground mixed model has actual d+uε product terms and a nonzero
incoming differential. Its diagonal first-entry cycle has no boundary,
and the canonical completed tensor map cannot produce it: every image
has a common finite coefficient support. The result distinguishes term
surjectivity from a general assertion about quasi-isomorphisms.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex CochainComplex.HomComplex
open scoped TensorProduct
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.NegativeProductDiagonalObstruction

abbrev M := MathlibExtTest.TensorProduct.NonflatProductDiagonal.M
abbrev F2 := MathlibExtTest.TensorProduct.NonflatProductDiagonal.F
abbrev U := ModuleCat.of ℤ M
abbrev ground := ModuleCat.of ℤ ℤ
abbrev original := NegativeCyclicCompletionFixture.model ground
abbrev F := (ModuleCat.tensorBifunctorAt ℤ).obj U
abbrev FC := F.mapHomologicalComplex (.up ℤ)
abbrev mapped := TensorCoefficients.graded U (NegativeCyclicCompletionFixture.graded ground)
abbrev T := M ⊗[ℤ] (ℤ × ℤ)

/-- The first ground coordinate is read through the native tensor unitor,
independently of the completed product comparison. -/
def first : T →ₗ[ℤ] M :=
  (TensorProduct.rid ℤ M).toLinearMap.comp
    (TensorProduct.map LinearMap.id (LinearMap.fst ℤ ℤ ℤ))

@[simp]
theorem first_tmul (m : M) (x : ℤ × ℤ) :
    first (m ⊗ₜ[ℤ] x) = x.1 • m := by
  simp [first, TensorProduct.map_tmul, TensorProduct.rid_tmul]

/-- The mapped mixed operator is the native image of the original
nonzero square-zero operator (a,b)↦(b,0). -/
abbrev mixed := F.map (NegativeCyclicCompletionFixture.tau ground)

theorem mixed_square : mixed ≫ mixed = 0 := by
  rw [← F.map_comp, NegativeCyclicCompletionFixture.tau_square, F.map_zero]

/-- The actual product differential reads the previous mapped mixed entry. -/
theorem raw_apply (n : ℤ) (x : ℕ → T) (i : ℕ) :
    GradedMixedCochainModels.differential mapped 0 n x i =
      match i with
      | 0 => 0
      | j + 1 => mixed (x j) := by
  cases i <;>
    simp [GradedMixedCochainModels.differential, incoming, mapped,
      TensorCoefficients.graded, NegativeCyclicCompletionFixture.graded,
      NegativeCyclicCompletionFixture.factor_d, NegativeCyclicCompletionFixture.epsilon,
      NegativeCyclicCompletionFixture.factor, Cochain.map_v, Cochain.mk_v,
      Nat.cast_add, add_assoc]

/-- The concrete mapped ground product has its actual square-zero differential. -/
theorem raw_square (n : ℤ) :
    GradedMixedCochainModels.differential mapped 0 n ≫
      GradedMixedCochainModels.differential mapped 0 (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  ext x i
  change GradedMixedCochainModels.differential mapped 0 (n + 1)
    (GradedMixedCochainModels.differential mapped 0 n x) i = 0
  cases i with
  | zero => simp [raw_apply]
  | succ j =>
    rw [raw_apply]
    cases j with
    | zero => simp [raw_apply]
    | succ k =>
      rw [raw_apply]
      change (mixed ≫ mixed) (x k) = 0
      rw [mixed_square]
      rfl

/-- This is the concrete full product cochain complex with the written
mixed differential, rather than a presumed tensor-product outcome. -/
def complex : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun n => GradedMixedCochainModels.term mapped 0 n)
    (fun n => GradedMixedCochainModels.differential mapped 0 n) raw_square

def model : NegativeCyclicModel mapped 0 where
  complex := complex
  termIso _ := Iso.refl _
  differential_eq _ := by simp [complex]

/-- The arbitrary nonflat coefficient still has the actual canonical
chain comparison to the constructed negative-product target. -/
def comparison : FC.obj original.complex ⟶ complex :=
  TensorCoefficients.comparison U original model

/-- The actual completed tensor map has the original canonical term map. -/
theorem comparison_f (n : ℤ) :
    comparison.f n = TensorCoefficients.termComparison U
      (NegativeCyclicCompletionFixture.graded ground) 0 n := by
  simp [comparison, TensorCoefficients.comparison, original,
    NegativeCyclicCompletionFixture.model, model]

/-- The diagonal uses a different coefficient basis vector in every
actual negative-product column. -/
def diagonal : complex.X 0 :=
  fun i => Finsupp.single i (1 : F2) ⊗ₜ[ℤ] (1, 0)

theorem diagonal_read (i : ℕ) : first (diagonal i) = Finsupp.single i (1 : F2) := by
  simp [diagonal]

theorem diagonal_cycle : complex.d 0 1 diagonal = 0 := by
  ext i
  cases i <;>
    simp [complex, raw_apply, diagonal, mixed, F, ModuleCat.tensorBifunctorAt,
      ModuleCat.tensorHomAt, NegativeCyclicCompletionFixture.tau]

theorem diagonal_not_boundary : diagonal ∉ LinearMap.range (complex.d (-1) 0).hom := by
  rintro ⟨x, hx⟩
  have h : (complex.d (-1) 0 x) 0 = 0 := by simp [complex, raw_apply]
  rw [hx] at h
  have hh := congrArg (fun z => first z 0) h
  norm_num [diagonal] at hh

/-- Taking first coordinates reduces the completed tensor map to the
actual scalar product map with the known finite-support obstruction. -/
theorem comparison_first (t : M ⊗[ℤ] (ℕ → ℤ × ℤ)) (i : ℕ) :
    first (comparison.f 0 t i) =
      MathlibExtTest.TensorProduct.NonflatProductDiagonal.comparison
        (TensorProduct.map LinearMap.id
          (LinearMap.piMap (fun _ : ℕ => LinearMap.fst ℤ ℤ ℤ)) t) i := by
  have h : (LinearMap.piMap (fun _ : ℕ => first)).comp (comparison.f 0).hom =
      MathlibExtTest.TensorProduct.NonflatProductDiagonal.comparison.comp
        (TensorProduct.map LinearMap.id
          (LinearMap.piMap (fun _ : ℕ => LinearMap.fst ℤ ℤ ℤ))) := by
    apply TensorProduct.ext'
    intro m x
    funext j
    simp [comparison_f, TensorCoefficients.termComparison, first,
      MathlibExtTest.TensorProduct.NonflatProductDiagonal.comparison, TensorProduct.piScalarRightHom_tmul]
  exact congrArg (fun z => z i) (LinearMap.congr_fun h t)

/-- No image of the actual completed tensor map can have the diagonal
coefficient support, even though every finite stage has its tensor chart. -/
theorem diagonal_not_in_range : diagonal ∉ LinearMap.range (comparison.f 0).hom := by
  rintro ⟨t, ht⟩
  let t' := TensorProduct.map (LinearMap.id : M →ₗ[ℤ] M)
    (LinearMap.piMap (fun _ : ℕ => LinearMap.fst ℤ ℤ ℤ)) t
  obtain ⟨s, hs⟩ := MathlibExtTest.TensorProduct.NonflatProductDiagonal.uniform_support t'
  obtain ⟨i, hi⟩ := Infinite.exists_not_mem_finset s
  have h := hs i i hi
  rw [← comparison_first t i] at h
  rw [ht, diagonal_read] at h
  norm_num at h

theorem comparison_not_surjective : ¬ Function.Surjective (comparison.f 0) := by
  intro h
  obtain ⟨t, ht⟩ := h diagonal
  exact diagonal_not_in_range ⟨t, ht⟩

/-- The concrete obstruction target retains a genuinely nonzero incoming
mixed differential on its actual cochain complex. -/
def initial : complex.X 0 :=
  fun i => if i = 0 then Finsupp.single 0 (1 : F2) ⊗ₜ[ℤ] (0, 1) else 0

theorem incoming_read : first (complex.d 0 1 initial 1) 0 = 1 := by
  simp [complex, raw_apply, initial, mixed, F, ModuleCat.tensorBifunctorAt,
    ModuleCat.tensorHomAt, NegativeCyclicCompletionFixture.tau]

theorem incoming_nonzero : complex.d 0 1 initial ≠ 0 := by
  intro h
  have hh := congrArg (fun x => first (x 1) 0) h
  rw [incoming_read] at hh
  norm_num at hh

example : complex.d 0 1 initial ≠ 0 := incoming_nonzero

example : ¬ Module.Flat ℤ M := MathlibExtTest.TensorProduct.NonflatProductDiagonal.coefficient_nonflat
example : first (diagonal 137) 137 = 1 := by simp [diagonal]
example : complex.d 0 1 diagonal = 0 := diagonal_cycle
example : diagonal ∉ LinearMap.range (complex.d (-1) 0).hom := diagonal_not_boundary
example : ¬ Function.Surjective (comparison.f 0) := comparison_not_surjective
example : diagonal ∉ LinearMap.range (comparison.f 0).hom := diagonal_not_in_range

end MathlibExtTest.NegativeProductDiagonalObstruction
