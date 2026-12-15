/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import MathlibExt.CategoryTheory.Filtration.SplitBiproduct
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.FinCases

/-!
# An integer coefficient with one identity grade and one failed grade

The original native filtration is `0 ⟶ ℤ ⟶ ℤ ⊞ ℤ`. Its two cokernel grades
have nonzero original unit classes, read as `1` by the native quotient charts.
The coefficient is the actual biproduct map with summands multiplication by
two and the identity. Its upper grade is the identity, while the lower class
is read as `2`; its lower grade and underlying map are not isomorphisms.

The failure is detected by the original first biproduct projection: no image
can have first coordinate `1`. A second coefficient with summands minus the
identity and the identity proves both finite graded conditions from the
actual native charts and then applies the finite comparison theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.FilteredObject CategoryTheory.FilteredObject.SplitBiproduct

namespace MathlibExtTest.IntegerFiniteGradedComparison

abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ

abbrev F : FilteredObject (ModuleCat ℤ) (Fin 3) := filteredObject Z Z

/-- The original first-grade class is the actual quotient projection of `1`. -/
abbrev lowerClass : gradedPiece lowerArrow F :=
  cokernel.π (F.filtration.diagram.map lowerArrow) (1 : ℤ)

/-- The original second-grade class uses the actual second-summand inclusion and quotient. -/
abbrev upperClass : gradedPiece upperArrow F :=
  ((biprod.inr : Z ⟶ F.X) ≫ cokernel.π (F.filtration.diagram.map upperArrow)) (1 : ℤ)

/-- The original first quotient class is read as the integer unit. -/
theorem lowerClass_read : (lowerGradeIso Z Z).hom lowerClass = 1 := by
  have h := congrArg (fun f => f (1 : ℤ)) (lowerGradeIso_π Z Z)
  simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using h

/-- The original second quotient class is read as the integer unit. -/
theorem upperClass_read : (upperGradeIso Z Z).hom upperClass = 1 := by
  have h : (biprod.inr : Z ⟶ F.X) ≫
      cokernel.π (F.filtration.diagram.map upperArrow) ≫ (upperGradeIso Z Z).hom = 𝟙 Z := by
    rw [upperGradeIso_π, biprod.inr_snd]
  simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
    congrArg (fun f => f (1 : ℤ)) h

private theorem nonzero_of_read_one {V : ModuleCat ℤ} (r : V ⟶ Z) (z : V)
    (hz : r z = 1) : z ≠ 0 := by
  intro h
  have hzero : r (0 : V) = 0 := r.hom.map_zero
  rw [h, hzero] at hz
  omega

/-- The original first graded piece contains a nonzero class. -/
theorem lowerClass_nonzero : lowerClass ≠ 0 := by
  exact nonzero_of_read_one _ _ lowerClass_read

/-- The original second graded piece contains a nonzero class. -/
theorem upperClass_nonzero : upperClass ≠ 0 := by
  exact nonzero_of_read_one _ _ upperClass_read

/-- The coefficient on the first integer summand is its actual scalar linear map. -/
def two : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- The first summand coefficient has its literal integer value. -/
theorem two_apply (z : ℤ) : two z = 2 * z := by
  simp only [two, ModuleCat.ofHom_apply, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul]

/-- The original first summand coefficient is nonzero. -/
theorem two_ne_zero : two ≠ 0 := by
  intro h
  have hh := congrArg (fun f => f (1 : ℤ)) h
  change two 1 = 0 at hh
  rw [two_apply] at hh
  omega

/-- The integer unit is absent from the image of the first summand coefficient. -/
theorem two_not_epi : ¬ Epi two := by
  intro h
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective two).1 h (1 : ℤ)
  rw [two_apply] at hz
  omega

/-- The original underlying coefficient is multiplication by two on only the first summand. -/
abbrev doubled : F ⟶ F := SplitBiproduct.map two (𝟙 Z)

/-- The nonzero original first grade is read as two after the coefficient map. -/
theorem doubled_lower_read :
    (lowerGradeIso Z Z).hom (((gradedPieceFunctor lowerArrow).map doubled) lowerClass) = 2 := by
  have h := congrArg (fun f => f lowerClass) (lowerGradeIso_naturality two (𝟙 Z))
  simpa only [CategoryTheory.comp_apply, lowerClass_read, two_apply, mul_one] using h

/-- The second graded coefficient is the identity on the actual quotient. -/
theorem doubled_upper_identity : (gradedPieceFunctor upperArrow).map doubled = 𝟙 _ := by
  apply (cancel_mono (upperGradeIso Z Z).hom).1
  simpa only [Category.comp_id, Category.id_comp] using
    upperGradeIso_naturality two (𝟙 Z)

/-- The original second unit class is fixed by the coefficient. -/
theorem doubled_upper_class_fixed :
    ((gradedPieceFunctor upperArrow).map doubled) upperClass = upperClass := by
  rw [doubled_upper_identity, CategoryTheory.id_apply]

/-- The missing first graded isomorphism is an actual obstruction in this example. -/
theorem doubled_lower_not_isIso : ¬ IsIso ((gradedPieceFunctor lowerArrow).map doubled) := by
  intro h
  letI := h
  haveI : Epi ((lowerGradeIso Z Z).hom ≫ two) := by
    rw [← lowerGradeIso_naturality two (𝟙 Z)]
    infer_instance
  haveI : Epi two := epi_of_epi (lowerGradeIso Z Z).hom two
  exact two_not_epi inferInstance

/-- The native first biproduct projection retains the literal doubled coordinate. -/
theorem doubled_fst (z : F.X) :
    (biprod.fst : F.X ⟶ Z) (doubled.hom z) = 2 * (biprod.fst : F.X ⟶ Z) z := by
  have h := congrArg (fun f => f z) (biprod.map_fst two (𝟙 Z))
  simpa only [SplitBiproduct.map_hom, CategoryTheory.comp_apply, two_apply] using h

/-- The original underlying coefficient is nonzero. -/
theorem doubled_hom_ne_zero : doubled.hom ≠ 0 := by
  intro h
  have hz := congrArg (fun f => (biprod.inl : Z ⟶ F.X) ≫ f ≫
    (biprod.fst : F.X ⟶ Z)) h
  change (biprod.inl : Z ⟶ F.X) ≫ (biprod.map two (𝟙 Z) ≫ biprod.fst) =
    biprod.inl ≫ ((0 : F.X ⟶ F.X) ≫ biprod.fst) at hz
  rw [biprod.map_fst, ← Category.assoc, biprod.inl_fst, Category.id_comp] at hz
  apply two_ne_zero
  simpa only [zero_comp, comp_zero] using hz

/-- The original first-unit vector is absent from the underlying coefficient image. -/
theorem doubled_hom_not_epi : ¬ Epi doubled.hom := by
  intro h
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective doubled.hom).1 h
    ((biprod.inl : Z ⟶ F.X) (1 : ℤ))
  have hread : (biprod.fst : F.X ⟶ Z) ((biprod.inl : Z ⟶ F.X) (1 : ℤ)) = 1 := by
    simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
      congrArg (fun f => f (1 : ℤ)) (biprod.inl_fst (X := Z) (Y := Z))
  have hfst := congrArg (fun w => (biprod.fst : F.X ⟶ Z) w) hz
  rw [doubled_fst, hread] at hfst
  omega

/-- An identity upper grade cannot replace the failed lower graded condition. -/
theorem doubled_hom_not_isIso : ¬ IsIso doubled.hom := by
  intro h
  letI := h
  exact doubled_hom_not_epi inferInstance

/-- Minus the identity is an actual integer-summand isomorphism. -/
def negativeIso : Z ≅ Z where
  hom := -𝟙 Z
  inv := -𝟙 Z
  hom_inv_id := by rw [Preadditive.neg_comp_neg, Category.id_comp]
  inv_hom_id := by rw [Preadditive.neg_comp_neg, Category.id_comp]

abbrev negative : F ⟶ F := SplitBiproduct.map (-𝟙 Z) (𝟙 Z)

/-- Both actual finite graded conditions follow from the native summand charts. -/
theorem negative_all_finite_grades : ∀ k : Fin 2,
    IsIso ((gradedPieceFunctor (adjacentChainArrow (𝟭 (Fin 3)) k)).map negative) := by
  haveI : IsIso (-𝟙 Z) := by
    change IsIso negativeIso.hom
    infer_instance
  intro k
  fin_cases k
  · change IsIso ((gradedPieceFunctor lowerArrow).map negative)
    exact lowerMap_isIso (-𝟙 Z) (𝟙 Z)
  · change IsIso ((gradedPieceFunctor upperArrow).map negative)
    exact upperMap_isIso (-𝟙 Z) (𝟙 Z)

/-- The finite comparison theorem earns the original negative coefficient isomorphism. -/
theorem negative_hom_isIso_from_finite_grades : IsIso negative.hom := by
  exact isIso_hom_of_zero_bottom_full_top_and_finite_grades (n := 2) (𝟭 (Fin 3)) negative
    (bottom_isZero Z Z) (bottom_isZero Z Z) negative_all_finite_grades

end MathlibExtTest.IntegerFiniteGradedComparison
