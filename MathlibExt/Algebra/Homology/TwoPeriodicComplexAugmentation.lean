/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicComplexExactness
public import MathlibExt.Algebra.Homology.TwoPeriodicComplexMaps
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# The cokernel augmentation of a two-object periodic complex

The degree-zero augmentation is the specified term chart followed by the
native cokernel projection of d₁₀. The native cokernel short complex gives
exactness at zero, while the two periodic exactness laws give exactness in
positive degrees. Compatible term maps induce the native cokernel maps and
commute with the whole augmented chain map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : TwoPeriodicComplexData C)

/-- The quotient resolved by the periodic complex. -/
abbrev target : C := cokernel D.d₁₀

/-- The original degree-zero quotient map in the complex term chart. -/
def augmentationZero : D.complex.X 0 ⟶ D.target :=
  D.termIsoZero.hom ≫ cokernel.π D.d₁₀

@[reassoc (attr := simp)]
theorem differential_comp_augmentationZero : D.complex.d 1 0 ≫ D.augmentationZero = 0 := by
  rw [augmentationZero, ← Category.assoc, D.complex_d_one_zero, Category.assoc,
    cokernel.condition, comp_zero]

/-- The native chain map to the cokernel in degree zero. -/
def augmentation : D.complex ⟶ (ChainComplex.single₀ C).obj D.target :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨D.augmentationZero, D.differential_comp_augmentationZero⟩

@[simp]
theorem augmentation_f_zero : D.augmentation.f 0 = D.augmentationZero := by
  simp only [augmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]

@[simp]
theorem augmentation_f_succ (n : ℕ) : D.augmentation.f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_tgt _ _

instance augmentationZero_epi : Epi D.augmentationZero := by
  dsimp [augmentationZero]
  infer_instance

/-- The degree-zero augmented short complex. -/
def augmentationShortComplex : ShortComplex C :=
  ShortComplex.mk (D.complex.d 1 0) D.augmentationZero
    D.differential_comp_augmentationZero

/-- The augmented short complex is the native cokernel sequence in the original term charts. -/
def augmentationShortComplexIso : D.augmentationShortComplex ≅
    ShortComplex.cokernelSequence D.d₁₀ :=
  ShortComplex.isoMk D.termIsoOne D.termIsoZero (Iso.refl D.target)
    D.complex_d_one_zero.symm
    (by simp only [augmentationZero, Iso.refl_hom, Category.comp_id])

/-- The augmentation is exact by the native cokernel universal property. -/
theorem augmentationShortComplex_exact : D.augmentationShortComplex.Exact :=
  (ShortComplex.exact_iff_of_iso D.augmentationShortComplexIso).2
    (ShortComplex.cokernelSequence_exact D.d₁₀)

/-- The two periodic exactness laws make the whole native augmentation a quasi-isomorphism. -/
theorem augmentation_quasiIso (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) : QuasiIso D.augmentation := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff]
      apply (ShortComplex.quasiIso_iff_of_zeros'
        ((HomologicalComplex.shortComplexFunctor' C (.down ℕ) 1 0 0).map D.augmentation)
        (by change D.complex.d 0 0 = 0; exact D.complex_d_ne 0 0 (by simp))
        (by change ((ChainComplex.single₀ C).obj D.target).d 1 0 = 0; simp)
        (by change ((ChainComplex.single₀ C).obj D.target).d 0 0 = 0; simp)).2
      constructor
      · change (ShortComplex.mk (D.complex.d 1 0) (D.augmentation.f 0) _).Exact
        simpa only [D.augmentation_f_zero] using D.augmentationShortComplex_exact
      · change Epi (D.augmentation.f 0)
        rw [D.augmentation_f_zero]
        infer_instance
  | succ n =>
      exact (HomologicalComplex.quasiIsoAt_iff_exactAt' D.augmentation (n + 1)
        (by apply ChainComplex.exactAt_succ_single_obj)).2 (D.complex_exactAt_succ h₀ h₁ n)

namespace Hom

variable {D} {E L : TwoPeriodicComplexData C}

/-- The native cokernel map induced by the two given term maps. -/
def targetMap (φ : Hom D E) : D.target ⟶ E.target :=
  cokernel.map D.d₁₀ E.d₁₀ φ.f₁ φ.f₀ φ.comm₁₀

/-- The quotient map retains the original degree-zero term map. -/
@[reassoc (attr := simp)]
theorem targetMap_π (φ : Hom D E) :
    cokernel.π D.d₁₀ ≫ φ.targetMap = φ.f₀ ≫ cokernel.π E.d₁₀ :=
  cokernel.π_desc _ _ _

@[simp]
theorem targetMap_id (D : TwoPeriodicComplexData C) : (id D).targetMap = 𝟙 D.target := by
  apply (cancel_epi (cokernel.π D.d₁₀)).1
  simp only [targetMap_π, id_f₀, Category.id_comp, Category.comp_id]

@[simp]
theorem targetMap_comp (φ : Hom D E) (ψ : Hom E L) :
    (φ.comp ψ).targetMap = φ.targetMap ≫ ψ.targetMap := by
  apply (cancel_epi (cokernel.π D.d₁₀)).1
  simp only [targetMap_π, targetMap_π_assoc, comp_f₀, Category.assoc]

/-- The constructed chain map commutes with the original degree-zero quotient map. -/
@[reassoc (attr := simp)]
theorem complexMap_augmentationZero (φ : Hom D E) :
    φ.complexMap.f 0 ≫ E.augmentationZero = D.augmentationZero ≫ φ.targetMap := by
  rw [augmentationZero, ← Category.assoc, φ.complexMap_f_zero, Category.assoc,
    ← φ.targetMap_π, augmentationZero]
  simp only [Category.assoc]

/-- The whole augmented chain-map square for the induced cokernel morphism. -/
@[reassoc (attr := simp)]
theorem complexMap_augmentation (φ : Hom D E) :
    φ.complexMap ≫ E.augmentation =
      D.augmentation ≫ (ChainComplex.single₀ C).map φ.targetMap := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, augmentation_f_zero]
  simpa using φ.complexMap_augmentationZero

end Hom
end CategoryTheory.TwoPeriodicComplexData
