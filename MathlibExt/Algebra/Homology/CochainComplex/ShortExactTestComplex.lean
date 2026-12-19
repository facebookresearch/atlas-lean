/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Tactic.NormNum

/-!
# Three-term exact tests for maps into a single cochain complex

A short complex A→B→C defines the actual integer cochain complex supported
in degrees 0,1,2, with its two original maps as differentials. It is acyclic
exactly when the short complex is short exact. Any map A→I gives a cochain
map to the single complex on I in degree zero.

A zero homotopy of this actual map supplies an extension B→I of A→I.
The extension is the original homotopy component in bidegree (1,0), followed
by the native single-object chart. In particular the test does not assume
an extension or choose a different quotient or map.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (S : ShortComplex C)

/-- The original three objects, with zero terms outside degrees 0,1,2. -/
def cochainTestTerm (i : ℤ) : C :=
  if i = 0 then S.X₁ else if i = 1 then S.X₂ else if i = 2 then S.X₃ else 0

private def cochainTestDifferential (i : ℤ) : S.cochainTestTerm i ⟶ S.cochainTestTerm (i + 1) := by
  by_cases h0 : i = 0
  · subst i
    exact S.f
  · by_cases h1 : i = 1
    · subst i
      exact S.g
    · exact 0

private theorem cochainTestDifferential_sq (i : ℤ) :
    S.cochainTestDifferential i ≫ S.cochainTestDifferential (i + 1) = 0 := by
  by_cases h0 : i = 0
  · subst i
    simpa only [cochainTestDifferential] using S.zero
  · by_cases h1 : i = 1
    · subst i
      simp only [cochainTestDifferential, comp_zero]
    · simp only [cochainTestDifferential, dif_neg h0, dif_neg h1, zero_comp]

/-- The actual short-complex test, with the original first and second maps. -/
def cochainTestComplex : CochainComplex C ℤ :=
  CochainComplex.of S.cochainTestTerm S.cochainTestDifferential S.cochainTestDifferential_sq

@[simp] theorem cochainTestComplex_X_zero : S.cochainTestComplex.X 0 = S.X₁ := rfl
@[simp] theorem cochainTestComplex_X_one : S.cochainTestComplex.X 1 = S.X₂ := rfl
@[simp] theorem cochainTestComplex_X_two : S.cochainTestComplex.X 2 = S.X₃ := rfl

/-- The first displayed differential is literally the given first map. -/
@[simp] theorem cochainTestComplex_d_zero : S.cochainTestComplex.d 0 1 = S.f := by
  exact CochainComplex.of_d _ _ _ 0

/-- The second displayed differential is literally the given second map. -/
@[simp] theorem cochainTestComplex_d_one : S.cochainTestComplex.d 1 2 = S.g := by
  exact CochainComplex.of_d _ _ _ 1

@[simp] theorem cochainTestComplex_d_other (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    S.cochainTestComplex.d i (i + 1) = 0 := by
  rw [cochainTestComplex, CochainComplex.of_d]
  simp only [cochainTestDifferential, dif_neg h0, dif_neg h1]

/-- Every other actual term is a zero object, independently of the two maps. -/
theorem cochainTestComplex_X_isZero (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    IsZero (S.cochainTestComplex.X i) := by
  change IsZero (S.cochainTestTerm i)
  simp only [cochainTestTerm, if_neg h0, if_neg h1, if_neg h2]
  exact isZero_zero C

/-- The endpoint injectivity/surjectivity and middle exactness make the
original three-term integer cochain complex acyclic. -/
theorem cochainTestComplex_acyclic (hS : S.ShortExact) : S.cochainTestComplex.Acyclic := by
  intro i
  apply (S.cochainTestComplex.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).mpr
  by_cases h0 : i = 0
  · subst i
    change (ShortComplex.mk (0 : 0 ⟶ S.X₁) S.f _).Exact
    letI : Mono S.f := hS.mono_f
    exact (ShortComplex.exact_iff_mono _ rfl).mpr inferInstance
  · by_cases h1 : i = 1
    · subst i
      exact hS.exact
    · by_cases h2 : i = 2
      · subst i
        change (ShortComplex.mk S.g (0 : S.X₃ ⟶ 0) _).Exact
        letI : Epi S.g := hS.epi_g
        exact (ShortComplex.exact_iff_epi _ rfl).mpr inferInstance
      · exact ShortComplex.exact_of_isZero_X₂ _ (S.cochainTestComplex_X_isZero i h0 h1 h2)

/-- Acyclicity of this literal test recovers all three short-exact conditions. -/
theorem cochainTestComplex_acyclic_iff : S.cochainTestComplex.Acyclic ↔ S.ShortExact := by
  refine ⟨fun h => ?_, S.cochainTestComplex_acyclic⟩
  have h0 := (S.cochainTestComplex.exactAt_iff' (-1) 0 1 (by simp) (by simp)).mp (h 0)
  have h1 := (S.cochainTestComplex.exactAt_iff' 0 1 2 (by simp) (by simp)).mp (h 1)
  have h2 := (S.cochainTestComplex.exactAt_iff' 1 2 3 (by simp) (by simp)).mp (h 2)
  change (ShortComplex.mk (0 : 0 ⟶ S.X₁) S.f _).Exact at h0
  change S.Exact at h1
  change (ShortComplex.mk S.g (0 : S.X₃ ⟶ 0) _).Exact at h2
  exact
    { exact := h1
      mono_f := (ShortComplex.exact_iff_mono _ rfl).mp h0
      epi_g := (ShortComplex.exact_iff_epi _ rfl).mp h2 }

private def testMapComponent {T : ShortComplex C} (φ : S ⟶ T) (i : ℤ) :
    S.cochainTestComplex.X i ⟶ T.cochainTestComplex.X i := by
  by_cases h0 : i = 0
  · subst i
    exact φ.τ₁
  · by_cases h1 : i = 1
    · subst i
      exact φ.τ₂
    · by_cases h2 : i = 2
      · subst i
        exact φ.τ₃
      · exact 0

/-- A short-complex map acts by its three original components on the
actual test complexes, retaining the two given commutative squares. -/
def cochainTestMap {T : ShortComplex C} (φ : S ⟶ T) : S.cochainTestComplex ⟶ T.cochainTestComplex :=
  CochainComplex.ofHom (testMapComponent S φ) (fun i => by
    by_cases h0 : i = 0
    · subst i
      exact φ.comm₁₂
    · by_cases h1 : i = 1
      · subst i
        exact φ.comm₂₃
      · rw [T.cochainTestComplex_d_other i h0 h1, S.cochainTestComplex_d_other i h0 h1,
          comp_zero, zero_comp])

@[simp] theorem cochainTestMap_f_zero {T : ShortComplex C} (φ : S ⟶ T) :
    (S.cochainTestMap φ).f 0 = φ.τ₁ := rfl
@[simp] theorem cochainTestMap_f_one {T : ShortComplex C} (φ : S ⟶ T) :
    (S.cochainTestMap φ).f 1 = φ.τ₂ := rfl
@[simp] theorem cochainTestMap_f_two {T : ShortComplex C} (φ : S ⟶ T) :
    (S.cochainTestMap φ).f 2 = φ.τ₃ := rfl

/-- The actual three-term construction is functorial. Zero terms are
handled by their native zero-object uniqueness, not reflected through a functor. -/
def cochainTestFunctor : ShortComplex C ⥤ CochainComplex C ℤ where
  obj S := S.cochainTestComplex
  map φ := cochainTestMap _ φ
  map_id S := by
    ext i
    by_cases h0 : i = 0
    · subst i
      rfl
    · by_cases h1 : i = 1
      · subst i
        rfl
      · by_cases h2 : i = 2
        · subst i
          rfl
        · exact (S.cochainTestComplex_X_isZero i h0 h1 h2).eq_of_src _ _
  map_comp {S T U} φ ψ := by
    ext i
    by_cases h0 : i = 0
    · subst i
      rfl
    · by_cases h1 : i = 1
      · subst i
        rfl
      · by_cases h2 : i = 2
        · subst i
          rfl
        · exact (S.cochainTestComplex_X_isZero i h0 h1 h2).eq_of_src _ _

/-- The original degree-zero map into the native single complex. -/
def cochainTestToSingle {I : C} (g : S.X₁ ⟶ I) :
    S.cochainTestComplex ⟶ (HomologicalComplex.single C (.up ℤ) 0).obj I :=
  HomologicalComplex.mkHomToSingle g (fun i hi => by
    have hi' : i = -1 := by change i + 1 = 0 at hi; omega
    subst i
    rw [S.cochainTestComplex_d_other (-1) (by decide) (by decide), zero_comp])

/-- The native single-object chart reads the SAME original map. -/
@[reassoc]
theorem cochainTestToSingle_f_zero {I : C} (g : S.X₁ ⟶ I) :
    (S.cochainTestToSingle g).f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 I).hom = g := by
  rw [cochainTestToSingle, HomologicalComplex.mkHomToSingle_f]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A zero homotopy yields the actual extension across the first map.
The extension is the homotopy's original (1,0) component, with its target chart. -/
def extensionOfCochainTestHomotopy {I : C} (g : S.X₁ ⟶ I)
    (h : Homotopy (S.cochainTestToSingle g) 0) : S.X₂ ⟶ I :=
  h.hom 1 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 I).hom

@[reassoc]
theorem extensionOfCochainTestHomotopy_comp {I : C} (g : S.X₁ ⟶ I)
    (h : Homotopy (S.cochainTestToSingle g) 0) :
    S.f ≫ S.extensionOfCochainTestHomotopy g h = g := by
  have hh := congrArg (fun f => f.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 I).hom)
    h.sub_eq_nullHomotopicMap
  simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.zero_f, sub_zero] at hh
  rw [Homotopy.nullHomotopicMap_f (k₂ := -1) (k₀ := 1)
      (by norm_num) (by rfl), HomologicalComplex.single_obj_d, comp_zero, add_zero,
    S.cochainTestComplex_d_zero, S.cochainTestToSingle_f_zero, Category.assoc] at hh
  exact hh.symm

/-- Consequently the actual single-target map cannot be nullhomotopic
when its original first component has no extension across the original first map. -/
theorem cochainTestToSingle_not_nullhomotopic {I : C} (g : S.X₁ ⟶ I)
    (h : ¬ ∃ s : S.X₂ ⟶ I, S.f ≫ s = g) :
    ¬ Nonempty (Homotopy (S.cochainTestToSingle g) 0) := by
  rintro ⟨H⟩
  exact h ⟨S.extensionOfCochainTestHomotopy g H, S.extensionOfCochainTestHomotopy_comp g H⟩

private def extensionMatrix {I : C} (s : S.X₂ ⟶ I) (i j : ℤ) :
    S.cochainTestComplex.X i ⟶ ((HomologicalComplex.single C (.up ℤ) 0).obj I).X j := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 0
    · subst j
      exact s ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 I).inv
    · exact 0
  · exact 0

private theorem extensionMatrix_zero {I : C} (s : S.X₂ ⟶ I) (i j : ℤ)
    (h : ¬ (ComplexShape.up ℤ).Rel j i) : S.extensionMatrix s i j = 0 := by
  by_cases hi : i = 1
  · subst i
    by_cases hj : j = 0
    · subst j
      exact False.elim (h (by rfl))
    · simp only [extensionMatrix, dif_pos rfl, dif_neg hj]
  · simp only [extensionMatrix, dif_neg hi]

/-- An actual extension gives the native zero homotopy, supported only
in the original (1,0) component and retaining the single-object chart. -/
def cochainTestHomotopyOfExtension {I : C} (g : S.X₁ ⟶ I)
    (s : S.X₂ ⟶ I) (hs : S.f ≫ s = g) : Homotopy (S.cochainTestToSingle g) 0 := by
  have he : Homotopy.nullHomotopicMap (S.extensionMatrix s) = S.cochainTestToSingle g := by
    ext i
    by_cases hi : i = 0
    · subst i
      rw [Homotopy.nullHomotopicMap_f (k₂ := -1) (k₀ := 1) (by norm_num) (by rfl)]
      simp only [extensionMatrix, HomologicalComplex.single_obj_d, comp_zero, add_zero,
        cochainTestComplex_d_zero, Category.assoc, ← hs]
      rw [cochainTestToSingle, HomologicalComplex.mkHomToSingle_f]
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 I i hi).eq_of_tgt _ _
  exact (Homotopy.ofEq he.symm).trans
    (Homotopy.nullHomotopy (S.extensionMatrix s) (S.extensionMatrix_zero s))

/-- Nullhomotopy of the actual single-target test is precisely extension
through the first original map; both maps of this equivalence are constructed. -/
theorem cochainTestToSingle_nullhomotopic_iff {I : C} (g : S.X₁ ⟶ I) :
    Nonempty (Homotopy (S.cochainTestToSingle g) 0) ↔
      ∃ s : S.X₂ ⟶ I, S.f ≫ s = g := by
  constructor
  · rintro ⟨h⟩
    exact ⟨S.extensionOfCochainTestHomotopy g h, S.extensionOfCochainTestHomotopy_comp g h⟩
  · rintro ⟨s, hs⟩
    exact ⟨S.cochainTestHomotopyOfExtension g s hs⟩

/-- Coefficient postcomposition retains the literal degree-zero test map. -/
@[reassoc]
theorem cochainTestToSingle_postcompose {I J : C} (g : S.X₁ ⟶ I) (a : I ⟶ J) :
    S.cochainTestToSingle g ≫ (HomologicalComplex.single C (.up ℤ) 0).map a =
      S.cochainTestToSingle (g ≫ a) := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    apply (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 J).hom).mp
    simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, S.cochainTestToSingle_f_zero, S.cochainTestToSingle_f_zero]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 J i hi).eq_of_tgt _ _

end CategoryTheory.ShortComplex
