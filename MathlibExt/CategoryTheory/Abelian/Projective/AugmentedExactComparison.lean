/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.ChainComplexAugmentation
public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveAugmentationHomotopy
public import MathlibExt.CategoryTheory.Abelian.Projective.ComplexLift
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.EpiMono

/-!
# Projective chain sources and exact augmented targets

In an abelian category `C`, a chain complex with projective terms maps
to any augmented complex whose augmentation is a quasi-isomorphism.
The target terms need not be projective. The native theorem
`ChainComplex.projectiveHomotopyOfCompQuasiIso` makes maps extending the same
resolved-object map homotopic. This module proves that they induce equal homology
maps after any additive functor, without requiring that functor to preserve
the target augmentation's quasi-isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} {K : ChainComplex C ℕ}

/-- The opposite degree-zero augmentation, built by the single-object lift. -/
def opCoaugmentation (ε : K ⟶ (single₀ C).obj X) :
    (CochainComplex.single₀ Cᵒᵖ).obj (Opposite.op X) ⟶ K.op :=
  (CochainComplex.fromSingle₀Equiv K.op (Opposite.op X)).symm
    ⟨(ε.f 0).op, by
      change (ε.f 0).op ≫ (K.d 1 0).op = 0
      rw [← op_comp]
      have hε : K.d 1 0 ≫ ε.f 0 = 0 := by
        rw [← ε.comm 1 0, HomologicalComplex.single_obj_d, comp_zero]
      rw [hε, op_zero]⟩

/-- Opposite augmentation keeps exactly the original degree-zero map. -/
theorem opCoaugmentation_f_zero (ε : K ⟶ (single₀ C).obj X) :
    (opCoaugmentation ε).f 0 = (ε.f 0).op :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- Its other components vanish because their original source is the single complex. -/
theorem opCoaugmentation_f_succ (ε : K ⟶ (single₀ C).obj X) (n : ℕ) :
    (opCoaugmentation ε).f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0
    (Opposite.op X) (n + 1) (by omega)).eq_of_src _ _

/-- In an abelian category `C`, if `ε : K → X[0]` is a
quasi-isomorphism of natural-index chain complexes, each positive
row `K^(n+2) → K^(n+1) → K^n` is exact. -/
theorem exact_succ_of_augmentedQuasiIso
    (ε : K ⟶ (single₀ C).obj X) [QuasiIso ε] (n : ℕ) :
    (ShortComplex.mk (K.d (n + 2) (n + 1)) (K.d (n + 1) n)
      (K.d_comp_d (n + 2) (n + 1) n)).Exact := by
  have hK : K.ExactAt (n + 1) :=
    (exactAt_iff_of_quasiIsoAt ε (n + 1)).mpr (exactAt_succ_single_obj X n)
  exact (HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n
    (by simp) (by simp)).mp hK

/-- Exactness of the opposite augmentation is dual to its original augmentation row. -/
theorem opCoaugmentation_exact_zero
    (ε : K ⟶ (single₀ C).obj X) [QuasiIso ε] :
    (ShortComplex.mk ((opCoaugmentation ε).f 0) (K.op.d 0 1)
      (by rw [(opCoaugmentation ε).comm 0 1,
        HomologicalComplex.single_obj_d, zero_comp])).Exact := by
  let S : ShortComplex C := ShortComplex.mk (K.d 1 0) (ε.f 0)
    (by rw [← ε.comm 1 0, HomologicalComplex.single_obj_d, comp_zero])
  let T : ShortComplex Cᵒᵖ := ShortComplex.mk
    ((opCoaugmentation ε).f 0) (K.op.d 0 1)
    (by rw [(opCoaugmentation ε).comm 0 1, HomologicalComplex.single_obj_d, zero_comp])
  let e : T ≅ S.op := ShortComplex.isoMk
    (Iso.refl (Opposite.op X))
    (Iso.refl (Opposite.op (K.X 0)))
    (Iso.refl (Opposite.op (K.X 1)))
    (by
      change 𝟙 _ ≫ (ε.f 0).op = (opCoaugmentation ε).f 0 ≫ 𝟙 _
      exact (Category.id_comp _).trans
        ((opCoaugmentation_f_zero ε).symm.trans (Category.comp_id _).symm))
    (by
      change 𝟙 _ ≫ (K.d 1 0).op = (K.d 1 0).op ≫ 𝟙 _
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  exact (ShortComplex.exact_iff_of_iso e).mpr (exact_augmentation ε).op

/-- Positive exactness passes to the original opposite complex in the same degrees. -/
theorem opCoaugmentation_exact_succ
    (ε : K ⟶ (single₀ C).obj X) [QuasiIso ε] (n : ℕ) :
    (ShortComplex.mk (K.op.d n (n + 1)) (K.op.d (n + 1) (n + 2))
      (K.op.d_comp_d n (n + 1) (n + 2))).Exact :=
  (exact_succ_of_augmentedQuasiIso ε n).op

end ChainComplex

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} {P Q : ChainComplex C ℕ}

/-- In an abelian category `C`, let `ε : P → X[0]` augment a
complex `P` with projective terms, and let `ρ : Q → Y[0]` be a quasi-isomorphism. Every
`f : X → Y` extends to a chain map `a : P → Q` with
`a ≫ ρ = ε ≫ single₀(f)`. -/
theorem exists_projectiveAugmentedExactComparison
    (ε : P ⟶ (ChainComplex.single₀ C).obj X)
    (ρ : Q ⟶ (ChainComplex.single₀ C).obj Y) [QuasiIso ρ]
    (hP : ∀ n : ℕ, Projective (P.X n)) (f : X ⟶ Y) :
    ∃ a : P ⟶ Q, a ≫ ρ = ε ≫ (ChainComplex.single₀ C).map f := by
  have : Epi (ρ.f 0) := ChainComplex.epi_augmentation_f_zero ρ
  exact ⟨ChainComplex.liftToAugmentedExact f P Q ε ρ hP
      (ChainComplex.exact_augmentation ρ)
      (ChainComplex.exact_succ_of_augmentedQuasiIso ρ),
    ChainComplex.liftToAugmentedExact_commutes f P Q ε ρ hP
      (ChainComplex.exact_augmentation ρ)
      (ChainComplex.exact_succ_of_augmentedQuasiIso ρ)⟩

/--
Agreement after the exact target augmentation earns a homotopy. Only the source terms are
projective.
-/
def projectiveAugmentedExactComparisonHomotopy
    (ρ : Q ⟶ (ChainComplex.single₀ C).obj Y) [QuasiIso ρ]
    (hP : ∀ n : ℕ, Projective (P.X n)) (a b : P ⟶ Q)
    (hab : a ≫ ρ = b ≫ ρ) : Homotopy a b := by
  haveI : ∀ n, Projective (P.X n) := hP
  exact ChainComplex.projectiveHomotopyOfCompQuasiIso ρ inferInstance a b hab

/-- For abelian `C`, `D` and additive `F : C → D`, let `P`
have projective terms and let `ρ : Q → Y[0]` be a
quasi-isomorphism. If `a,b : P → Q` agree after `ρ`, then
`F(a)` and `F(b)` induce equal maps on homology in every
natural-number degree. -/
theorem projectiveAugmentedExactComparison_homologyMap_eq
    {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    (ρ : Q ⟶ (ChainComplex.single₀ C).obj Y) [QuasiIso ρ]
    (hP : ∀ n : ℕ, Projective (P.X n)) (a b : P ⟶ Q)
    (hab : a ≫ ρ = b ≫ ρ) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map a) n =
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map b) n := by
  haveI : ∀ n, Projective (P.X n) := hP
  exact (F.mapHomotopy
    (ChainComplex.projectiveHomotopyOfCompQuasiIso ρ inferInstance a b hab)).homologyMap_eq n

end CategoryTheory
