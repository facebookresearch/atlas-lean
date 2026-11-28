/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.FromNonnegativeCochains
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Tactic

/-!
# Integer δ-functors and a positive-degree connecting square

Both homological and cohomological constructors are instantiated on categories of
nonnegative complexes, using extension by zero to integer degrees. Their missing
adjacent degree is proved zero, and degree-zero homology contains the nonzero class `7`.
The nonnegative cohomological comparison is also used on the short exact cochain
sequence whose middle differential is multiplication by `2`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace FromComplexIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev A := CochainComplex C ℕ
private abbrev Ah := ChainComplex C ℕ
private abbrev Fup := ComplexShape.embeddingUpNat.extendFunctor C
private abbrev Fdown := ComplexShape.embeddingDownNat.extendFunctor C

private theorem upExact (S : ShortComplex.ShortExactSequences A) : (S.obj.map Fup).ShortExact :=
  ShortComplex.ShortExact.map_extendFunctor ComplexShape.embeddingUpNat S.obj S.property

private theorem downExact (S : ShortComplex.ShortExactSequences Ah) :
    (S.obj.map Fdown).ShortExact :=
  ShortComplex.ShortExact.map_extendFunctor ComplexShape.embeddingDownNat S.obj S.property

private theorem upNegativeZero (K : A) : IsZero ((Fup.obj K).homology (-1)) := by
  have hX : IsZero ((Fup.obj K).X (-1)) :=
    K.isZero_extend_X ComplexShape.embeddingUpNat (-1) (fun n hn => by
      change (n : ℤ) = -1 at hn
      omega)
  have h : (Fup.obj K).ExactAt (-1) := ShortComplex.exact_of_isZero_X₂ _ hX
  exact h.isZero_homology

private theorem downPositiveZero (K : Ah) : IsZero ((Fdown.obj K).homology 1) := by
  have hX : IsZero ((Fdown.obj K).X 1) :=
    K.isZero_extend_X ComplexShape.embeddingDownNat 1 (fun n hn => by
      change -(n : ℤ) = 1 at hn
      omega)
  have h : (Fdown.obj K).ExactAt 1 := ShortComplex.exact_of_isZero_X₂ _ hX
  exact h.isZero_homology

private def cohomological := CohomologicalDeltaFunctor.ofHomology A C Fup upExact
  (fun n => (n : ℤ)) (fun n => by change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ); simp)
  (-1 : ℤ) (by change (-1 : ℤ) + 1 = 0; norm_num) upNegativeZero

private def homological := HomologicalDeltaFunctor.ofHomology Ah C Fdown downExact
  (fun n => -(n : ℤ)) (fun n => by
    change -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ)
    push_cast
    omega)
  (1 : ℤ) (by change -(0 : ℤ) + 1 = 1; norm_num) downPositiveZero

private theorem identityExact (S : ShortComplex.ShortExactSequences A) :
    (S.obj.map (𝟭 A)).ShortExact := by
  change S.obj.ShortExact
  exact S.property

private abbrev nonnegative :=
  CohomologicalDeltaFunctor.ofNonnegativeCochains A C (𝟭 A) identityExact
private abbrev X := (CochainComplex.single₀ C).obj Z
private abbrev Xh := (ChainComplex.single₀ C).obj Z

private def cohomologicalZeroIso : (cohomological.T 0).obj X ≅ Z :=
  X.extendHomologyIso ComplexShape.embeddingUpNat (by rfl) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) (0 : ℕ) Z

private def homologicalZeroIso : (homological.T 0).obj Xh ≅ Z :=
  Xh.extendHomologyIso ComplexShape.embeddingDownNat (by rfl) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) (0 : ℕ) Z

private def nonnegativeZeroFunctorIso :
    CochainComplex.single₀ C ⋙ nonnegative.T 0 ≅ 𝟭 C :=
  Functor.isoWhiskerLeft (CochainComplex.single₀ C)
      (CohomologicalDeltaFunctor.ofNonnegativeCochainsHomologyIso A C (𝟭 A) identityExact 0) ≪≫
    HomologicalComplex.homologyFunctorSingleIso C (ComplexShape.up ℕ) (0 : ℕ)

private def nonnegativeClass : (nonnegative.T 0).obj X :=
  (nonnegativeZeroFunctorIso.app Z).inv.hom (7 : ℤ)

example : (nonnegativeZeroFunctorIso.app Z).hom.hom nonnegativeClass = (7 : ℤ) :=
  ModuleCat.hom_inv_apply (nonnegativeZeroFunctorIso.app Z) (7 : ℤ)

example : nonnegativeClass ≠ 0 := by
  intro h
  have hValue := congrArg (nonnegativeZeroFunctorIso.app Z).hom.hom h
  rw [map_zero] at hValue
  have hSeven := ModuleCat.hom_inv_apply (nonnegativeZeroFunctorIso.app Z) (7 : ℤ)
  change (nonnegativeZeroFunctorIso.app Z).hom.hom nonnegativeClass = (7 : ℤ) at hSeven
  rw [hSeven] at hValue
  exact (by decide : (7 : ℤ) ≠ 0) hValue

example :
    (nonnegative.T 0).map ((CochainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z)) ≫
        nonnegativeZeroFunctorIso.hom.app Z =
      nonnegativeZeroFunctorIso.hom.app Z ≫ ((2 : ℤ) • 𝟙 Z) :=
  nonnegativeZeroFunctorIso.hom.naturality ((2 : ℤ) • 𝟙 Z)

private lemma integerModuleNotZero : ¬ IsZero Z := by
  intro h
  have hid := h.eq_of_src (𝟙 Z) 0
  have hValue := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) hid
  change (1 : ℤ) = 0 at hValue
  norm_num at hValue

example : ¬ IsZero ((cohomological.T 0).obj X) := by
  intro h
  exact integerModuleNotZero (cohomologicalZeroIso.isZero_iff.1 h)

example : ¬ IsZero ((homological.T 0).obj Xh) := by
  intro h
  exact integerModuleNotZero (homologicalZeroIso.isZero_iff.1 h)

private def middleObjects : ℕ → C
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

private def middleD : ∀ n, middleObjects n ⟶ middleObjects (n + 1)
  | 0 => (2 : ℤ) • 𝟙 Z
  | _ + 1 => 0

private abbrev middle : A := CochainComplex.of middleObjects middleD (by
  intro n
  cases n with
  | zero => exact comp_zero
  | succ n => exact zero_comp)

private abbrev Y := (HomologicalComplex.single C (ComplexShape.up ℕ) 1).obj Z

private def subComponent : ∀ n, Y.X n ⟶ middle.X n
  | 0 => 0
  | 1 => 𝟙 Z
  | _ + 2 => 0

private def quotientComponent : ∀ n, middle.X n ⟶ X.X n
  | 0 => 𝟙 Z
  | _ + 1 => 0

private def inclusion : Y ⟶ middle := CochainComplex.ofHom subComponent (by
  intro n
  cases n with
  | zero =>
    change (0 : (0 : C) ⟶ Z) ≫ ((2 : ℤ) • 𝟙 Z) = (0 : (0 : C) ⟶ Z) ≫ 𝟙 Z
    simp only [zero_comp]
  | succ n =>
    simp only [middle, CochainComplex.of_d, middleD, HomologicalComplex.single_obj_d,
      CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero])

private def quotient : middle ⟶ X := CochainComplex.ofHom quotientComponent (by
  intro n
  simp [quotientComponent, HomologicalComplex.single_obj_d])

private lemma inclusion_quotient : inclusion ≫ quotient = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  change inclusion.f n ≫ quotient.f n = (0 : Y.X n ⟶ X.X n)
  cases n with
  | zero =>
    change (0 : (0 : C) ⟶ Z) ≫ (𝟙 Z) = (0 : (0 : C) ⟶ Z)
    exact CategoryTheory.Limits.zero_comp
  | succ n => simp [inclusion, quotient, quotientComponent]

private def sequence : ShortComplex A := ShortComplex.mk inclusion quotient inclusion_quotient

private def sequenceShortExact : sequence.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  rcases n with _ | _ | n
  · let S : ShortComplex C := ShortComplex.mk (0 : 0 ⟶ Z) (𝟙 Z) (by simp)
    let s : S.Splitting :=
      { r := 0
        s := 𝟙 Z
        f_r := Subsingleton.elim _ _
        s_g := by simp [S]
        id := by simp [S] }
    simpa [S, X, Y, sequence, ShortComplex.map, HomologicalComplex.eval, inclusion, quotient,
      subComponent, quotientComponent, HomologicalComplex.single, CochainComplex.single₀,
      middle, middleObjects] using s.shortExact
  · let S : ShortComplex C := ShortComplex.mk (𝟙 Z) (0 : Z ⟶ 0) (by simp)
    let s : S.Splitting :=
      { r := 𝟙 Z
        s := 0
        f_r := by simp [S]
        s_g := Subsingleton.elim _ _
        id := by simp [S] }
    simpa [S, X, Y, sequence, ShortComplex.map, HomologicalComplex.eval, inclusion, quotient,
      subComponent, quotientComponent, HomologicalComplex.single, CochainComplex.single₀,
      middle, middleObjects] using s.shortExact
  · let S : ShortComplex C :=
      ShortComplex.mk (0 : (0 : C) ⟶ (0 : C)) (0 : (0 : C) ⟶ (0 : C)) (by simp)
    let s : S.Splitting :=
      { r := 0
        s := 0
        f_r := Subsingleton.elim _ _
        s_g := Subsingleton.elim _ _
        id := Subsingleton.elim _ _ }
    simpa [S, X, Y, sequence, ShortComplex.map, HomologicalComplex.eval, inclusion, quotient,
      subComponent, quotientComponent, HomologicalComplex.single, CochainComplex.single₀,
      middle, middleObjects] using s.shortExact

private def S : ShortComplex.ShortExactSequences A := ⟨sequence, sequenceShortExact⟩

example : (middle.d 0 1).hom (1 : ℤ) = (2 : ℤ) := by
  have hd : middle.d 0 1 = (2 : ℤ) • 𝟙 Z :=
    CochainComplex.of_d middleObjects middleD (0 : ℕ)
  exact (congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) hd).trans (by rfl)

example :
    (CohomologicalDeltaFunctor.ofNonnegativeCochainsHomologyIso
        A C (𝟭 A) identityExact 0).hom.app S.obj.X₃ ≫
        (identityExact S).δ 0 1 rfl =
      (nonnegative.connecting 0).app S ≫
        (CohomologicalDeltaFunctor.ofNonnegativeCochainsHomologyIso
          A C (𝟭 A) identityExact 1).hom.app S.obj.X₁ :=
  CohomologicalDeltaFunctor.ofNonnegativeCochains_connecting_app A C (𝟭 A) identityExact 0 S

example : Mono ((nonnegative.T 0).map sequence.f) := nonnegative.monoZero S

end FromComplexIntegerTests
