/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import Mathlib.Algebra.Homology.AlternatingConst
public import MathlibExt.Algebra.Homology.ProjectiveResolutionAugment

/-!
# Projective resolutions from alternating endomorphisms

Let `U` be a projective object of an abelian category, with endomorphisms `φ,ψ` whose
two composites vanish and whose alternating short complexes are exact. An exact epic
augmentation `U --π→ X` after `ψ` makes the native alternating constant complex a
projective resolution of `X`.

Its objects are `U` in every degree, and its differential from degree `n+1` is `φ`
when `n+1` is even and `ψ` when it is odd. The construction uses Mathlib's existing
alternating constant complex and the augmentation quasi-isomorphism criterion.
The category object and morphism universes are independent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  (U : C) {φ ψ : U ⟶ U} (hOdd : φ ≫ ψ = 0) (hEven : ψ ≫ φ = 0)

private abbrev alternatingComplex : ChainComplex C ℕ :=
  HomologicalComplex.alternatingConst U hOdd hEven
    (fun _ _ => ComplexShape.down_nat_odd_add)

private lemma alternatingComplex_d_succ (n : ℕ) :
    (alternatingComplex U hOdd hEven).d (n + 1) n =
      if Even (n + 1) then φ else ψ := by
  simp [alternatingComplex, HomologicalComplex.alternatingConst, ComplexShape.down_Rel]

private lemma alternatingComplex_d_one_zero :
    (alternatingComplex U hOdd hEven).d 1 0 = ψ := by
  simpa using alternatingComplex_d_succ U hOdd hEven 0

private lemma alternatingComplex_exact_succ
    (hOddExact : (ShortComplex.mk φ ψ hOdd).Exact)
    (hEvenExact : (ShortComplex.mk ψ φ hEven).Exact) (n : ℕ) :
    (alternatingComplex U hOdd hEven).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff'
    (alternatingComplex U hOdd hEven) (n + 2) (n + 1) n (by simp) (by simp)]
  rcases (n + 1).even_or_odd with hn | hn
  · exact ShortComplex.exact_of_iso
      (HomologicalComplex.alternatingConstScIsoEven U hOdd hEven
        (fun _ _ => ComplexShape.down_nat_odd_add)
        (i := n + 2) (j := n + 1) (k := n) rfl rfl hn).symm hEvenExact
  · exact ShortComplex.exact_of_iso
      (HomologicalComplex.alternatingConstScIsoOdd U hOdd hEven
        (fun _ _ => ComplexShape.down_nat_odd_add)
        (i := n + 2) (j := n + 1) (k := n) rfl rfl hn).symm hOddExact

private lemma alternatingComplex_augment_acyclic
    (hOddExact : (ShortComplex.mk φ ψ hOdd).Exact)
    (hEvenExact : (ShortComplex.mk ψ φ hEven).Exact)
    {X : C} (π : U ⟶ X) (w : ψ ≫ π = 0)
    (hAug : (ShortComplex.mk ψ π w).Exact) (hEpi : Epi π)
    (w' : (alternatingComplex U hOdd hEven).d 1 0 ≫ π = 0) :
    ((alternatingComplex U hOdd hEven).augment π w').Acyclic := by
  intro i
  rcases i with (_ | _ | n)
  · rw [HomologicalComplex.exactAt_iff'
      ((alternatingComplex U hOdd hEven).augment π w') 1 0 0 (by simp) (by simp)]
    apply (ShortComplex.exact_iff_epi _ rfl).mpr
    change Epi π
    exact hEpi
  · rw [HomologicalComplex.exactAt_iff'
      ((alternatingComplex U hOdd hEven).augment π w') 2 1 0 (by simp) (by simp)]
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    rw [ChainComplex.augment_d_succ_succ, ChainComplex.augment_d_one_zero,
      alternatingComplex_d_one_zero]
    dsimp only [ChainComplex.augment, alternatingComplex, HomologicalComplex.alternatingConst]
    exact hAug
  · rw [HomologicalComplex.exactAt_iff'
      ((alternatingComplex U hOdd hEven).augment π w')
        (n + 3) (n + 2) (n + 1) (by simp) (by simp)]
    have hn := alternatingComplex_exact_succ U hOdd hEven hOddExact hEvenExact n
    rw [HomologicalComplex.exactAt_iff'
      (alternatingComplex U hOdd hEven) (n + 2) (n + 1) n (by simp) (by simp)] at hn
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at hn ⊢
    rw [ChainComplex.augment_d_succ_succ, ChainComplex.augment_d_succ_succ]
    dsimp only [ChainComplex.augment]
    exact hn

variable [Projective U]

/-- The native alternating complex of a projective object resolves an exact epic
augmentation. Both alternating exactness conditions are retained, and the augmentation
follows `ψ`, the degree-one differential. -/
def ofAlternatingConst
    (hOddExact : (ShortComplex.mk φ ψ hOdd).Exact)
    (hEvenExact : (ShortComplex.mk ψ φ hEven).Exact)
    {X : C} (π : U ⟶ X) (w : ψ ≫ π = 0)
    (hAug : (ShortComplex.mk ψ π w).Exact) (hEpi : Epi π) :
    ProjectiveResolution X := by
  let K : ChainComplex C ℕ := HomologicalComplex.alternatingConst U hOdd hEven
    (fun _ _ => ComplexShape.down_nat_odd_add)
  let w' : K.d 1 0 ≫ π = 0 := by
    rw [alternatingComplex_d_one_zero]
    exact w
  exact
    { complex := K
      projective _n := by
        change Projective U
        infer_instance
      π := (ChainComplex.toSingle₀Equiv K X).symm ⟨π, w'⟩
      quasiIso := by
        apply ChainComplex.quasiIso_toSingle₀_of_augment_acyclic K X π w'
        exact alternatingComplex_augment_acyclic U hOdd hEven
          hOddExact hEvenExact π w hAug hEpi w' }

variable (hOddExact : (ShortComplex.mk φ ψ hOdd).Exact)
  (hEvenExact : (ShortComplex.mk ψ φ hEven).Exact)
  {X : C} (π : U ⟶ X) (w : ψ ≫ π = 0)
  (hAug : (ShortComplex.mk ψ π w).Exact) (hEpi : Epi π)

/-- Every term of the alternating projective resolution is the given projective object. -/
@[simp]
theorem ofAlternatingConst_X (n : ℕ) :
    (ofAlternatingConst U hOdd hEven hOddExact hEvenExact π w hAug hEpi).complex.X n = U :=
  rfl

/-- The successor differential retains the native alternating parity convention. -/
theorem ofAlternatingConst_d_succ (n : ℕ) :
    (ofAlternatingConst U hOdd hEven hOddExact hEvenExact π w hAug hEpi).complex.d
        (n + 1) n = if Even (n + 1) then φ else ψ :=
  alternatingComplex_d_succ U hOdd hEven n

/-- The degree-one differential of the alternating resolution is `ψ`. -/
@[simp]
theorem ofAlternatingConst_d_one_zero :
    (ofAlternatingConst U hOdd hEven hOddExact hEvenExact π w hAug hEpi).complex.d 1 0 = ψ :=
  alternatingComplex_d_one_zero U hOdd hEven

/-- The degree-zero augmentation is the specified map `π : U → X`. -/
@[simp]
theorem ofAlternatingConst_π_f_zero :
    (ofAlternatingConst U hOdd hEven hOddExact hEvenExact π w hAug hEpi).π.f 0 = π := by
  dsimp only [ofAlternatingConst]
  exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero
    (C := HomologicalComplex.alternatingConst U hOdd hEven
      (fun _ _ => ComplexShape.down_nat_odd_add)) (X := X) π _

end CategoryTheory.ProjectiveResolution
