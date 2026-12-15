/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# The native two-term augmentation of a short exact sequence

For a short complex `A → B → T`, the native inductive chain constructor gives
the two-term complex `A → B` in degrees one and zero. Its augmentation is the
original map `B → T`. If the short complex is short exact, this augmentation is
a quasi-isomorphism.

Extension along the native natural-to-integer embedding gives the original
two-term cochain complex in degrees `-1` and zero and its quasi-isomorphism to
`T[0]`. All objects, differentials and the supported augmentation component are
those of the given short complex; no cokernel or quotient object is chosen.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private def zeroNext {X₀ X₁ : C} (f : X₁ ⟶ X₀) :
    Σ' (Z : C) (g : Z ⟶ X₁), g ≫ f = 0 :=
  ⟨0, 0, by simp⟩

/-- The two-term chain complex is the existing native inductive constructor. -/
def twoTermChain (S : ShortComplex C) : ChainComplex C ℕ :=
  ChainComplex.mk' S.X₂ S.X₁ S.f (by exact zeroNext)

@[simp]
theorem twoTermChain_X_zero (S : ShortComplex C) : (twoTermChain S).X 0 = S.X₂ := rfl

@[simp]
theorem twoTermChain_X_one (S : ShortComplex C) : (twoTermChain S).X 1 = S.X₁ := rfl

@[simp]
theorem twoTermChain_d_one_zero (S : ShortComplex C) :
    (twoTermChain S).d 1 0 = S.f :=
  ChainComplex.mk'_d_1_0 S.X₂ S.X₁ S.f zeroNext

/-- The native higher-degree coordinates are zero objects. -/
def twoTermChainXIsoZero (S : ShortComplex C) (n : ℕ) :
    (twoTermChain S).X (n + 2) ≅ (0 : C) :=
  ChainComplex.mk'XIso S.X₂ S.X₁ S.f (by exact zeroNext) n

theorem twoTermChain_isZero_X (S : ShortComplex C) (n : ℕ) :
    IsZero ((twoTermChain S).X (n + 2)) :=
  IsZero.of_iso (isZero_zero C) (twoTermChainXIsoZero S n)

@[simp]
theorem twoTermChain_d_succ_succ (S : ShortComplex C) (n : ℕ) :
    (twoTermChain S).d (n + 2) (n + 1) = 0 := by
  unfold twoTermChain
  rw [ChainComplex.mk'_d]
  simp only [zeroNext, comp_zero]

/-- The augmentation has the original short-complex map in degree zero. -/
def twoTermAugmentation (S : ShortComplex C) :
    twoTermChain S ⟶ (ChainComplex.single₀ C).obj S.X₃ :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨S.g, by simpa only [twoTermChain, ChainComplex.mk'_d_1_0] using S.zero⟩

@[simp]
theorem twoTermAugmentation_f_zero (S : ShortComplex C) :
    (twoTermAugmentation S).f 0 = S.g :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- Short exactness earns the quasi-isomorphism of the actual augmentation. -/
theorem twoTermAugmentation_quasiIso (S : ShortComplex C) (hS : S.ShortExact) :
    HomologicalComplex.QuasiIso (twoTermAugmentation S) := by
  rw [HomologicalComplex.quasiIso_iff]
  rintro (_ | n)
  · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · change (ShortComplex.mk ((twoTermChain S).d 1 0)
        ((twoTermAugmentation S).f 0) _).Exact ∧ Epi ((twoTermAugmentation S).f 0)
      rw [twoTermChain_d_one_zero, twoTermAugmentation_f_zero]
      exact ⟨hS.exact, hS.epi_g⟩
    all_goals rfl
  · rw [HomologicalComplex.quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
      cases n with
      | zero =>
          apply (ShortComplex.exact_iff_mono (S := _)
            (twoTermChain_d_succ_succ S 0)).2
          simpa only [HomologicalComplex.sc', twoTermChain_d_one_zero] using hS.mono_f
      | succ n =>
          apply ShortComplex.exact_of_isZero_X₂
          exact twoTermChain_isZero_X S n
    · apply ChainComplex.exactAt_succ_single_obj

/-- The same two-term complex in cochain degrees `-1` and zero. -/
def twoTermCochain (S : ShortComplex C) : CochainComplex C ℤ :=
  (twoTermChain S).extend ComplexShape.embeddingDownNat

/-- The native extension of the original augmentation, followed by the native
single-object comparison. -/
def twoTermCochainAugmentation (S : ShortComplex C) :
    twoTermCochain S ⟶ (CochainComplex.singleFunctor C 0).obj S.X₃ :=
  HomologicalComplex.extendMap (twoTermAugmentation S) ComplexShape.embeddingDownNat ≫
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat S.X₃ 0 0 (by simp)).hom

theorem twoTermCochainAugmentation_quasiIso (S : ShortComplex C) (hS : S.ShortExact) :
    HomologicalComplex.QuasiIso (twoTermCochainAugmentation S) := by
  letI := twoTermAugmentation_quasiIso S hS
  unfold twoTermCochainAugmentation
  infer_instance

end CategoryTheory.ShortComplex
