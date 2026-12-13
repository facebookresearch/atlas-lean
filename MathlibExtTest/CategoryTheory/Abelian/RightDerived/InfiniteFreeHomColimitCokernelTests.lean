/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ColimitComparisonKernelCokernel
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public meta import Mathlib.Tactic

/-!
# An infinite-index nonzero cokernel of the canonical derived-colimit comparison

The native Hom functor from the countably generated free integer module is
left exact. Its canonical comparison on a discrete countable coproduct misses
the original diagonal morphism. Diagonal coefficients modulo finitely supported
functions kill every original source injection and detect that cokernel class.
The class is formed through the original R0 unit before any decoder is defined.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.InfiniteFreeHomColimitCokernel

abbrev C := ModuleCat.{0} ℤ
abbrev J := Discrete ℕ
abbrev M : C := ModuleCat.of ℤ ℤ
abbrev V : C := ModuleCat.of ℤ (ℕ →₀ ℤ)
abbrev F : C ⥤ C := ihom V
abbrev X : J ⥤ C := (Functor.const J).obj M

local instance : F.Additive := by
  change ((linearCoyoneda ℤ C).obj (Opposite.op V)).Additive
  infer_instance
local instance : PreservesFiniteLimits F := by infer_instance

/-- The original free-module injection, with no target-reader choice. -/
def basis (i : ℕ) : M ⟶ V := ModuleCat.ofHom (Finsupp.lsingle i)

/-- The diagonal morphism uses the ORIGINAL native input colimit injections. -/
def diagonal : V ⟶ colimit X :=
  ModuleCat.ofHom (Finsupp.lsum ℤ fun i => (colimit.ι X (Discrete.mk i)).hom)

/-- The original class is the actual native R0 unit of that diagonal morphism. -/
def rawClass : (F.rightDerived 0).obj (colimit X) :=
  F.toRightDerivedZero.app (colimit X) diagonal

/-- The native constant diagram has the actual free-module coproduct cocone. -/
def freeCocone : Cocone X where
  pt := V
  ι :=
    { app := fun j => basis j.as
      naturality := by
        rintro ⟨i⟩ ⟨j⟩ f
        have h : i = j := Discrete.eq_of_hom f
        subst j
        simp [X] }

/-- Its universal morphism is the native linear finite sum of the given cocone maps. -/
def freeIsColimit : IsColimit freeCocone where
  desc c := ModuleCat.ofHom (Finsupp.lsum ℤ fun i => (c.ι.app (Discrete.mk i)).hom)
  fac c j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Finsupp.lsum ℤ (fun i => (c.ι.app (Discrete.mk i)).hom)
      (Finsupp.single j.as x) = c.ι.app j x
    rw [Finsupp.lsum_single]
  uniq c m hm := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro i x
    have h := congrArg (fun f : M ⟶ c.pt => f x) (hm (Discrete.mk i))
    change m (Finsupp.single i x) = c.ι.app (Discrete.mk i) x at h
    change m (Finsupp.single i x) =
      Finsupp.lsum ℤ (fun k => (c.ι.app (Discrete.mk k)).hom) (Finsupp.single i x)
    rw [Finsupp.lsum_single]
    exact h

/-- The input colimit chart is earned from that original cocone. -/
def freeIso : colimit X ≅ V :=
  (colimit.isColimit X).coconePointUniqueUpToIso freeIsColimit

theorem freeIso_injection (i : ℕ) : colimit.ι X (Discrete.mk i) ≫ freeIso.hom = basis i :=
  (colimit.isColimit X).comp_coconePointUniqueUpToIso_hom freeIsColimit (Discrete.mk i)

theorem diagonal_basis (i : ℕ) : basis i ≫ diagonal = colimit.ι X (Discrete.mk i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Finsupp.lsum ℤ (fun k => (colimit.ι X (Discrete.mk k)).hom)
    (Finsupp.single i x) = colimit.ι X (Discrete.mk i) x
  rw [Finsupp.lsum_single]

/-- The original diagonal becomes the identity only AFTER the computed input chart. -/
theorem diagonal_chart : diagonal ≫ freeIso.hom = 𝟙 V := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i x
  have h : basis i ≫ (diagonal ≫ freeIso.hom) = basis i := by
    rw [← Category.assoc, diagonal_basis, freeIso_injection]
  exact congrArg (fun f : M ⟶ V => f x) h

/-- Finite-support functions are included in the unrestricted countable product. -/
def finiteIntoProduct : (ℕ →₀ ℤ) →ₗ[ℤ] (ℕ → ℤ) where
  toFun v := fun n => v n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev finiteSupport : Submodule ℤ (ℕ → ℤ) := LinearMap.range finiteIntoProduct
abbrev Q : C := ModuleCat.of ℤ ((ℕ → ℤ) ⧸ finiteSupport)

/-- The diagonal coefficient map is linear on genuine endomorphisms of the free module. -/
def linearDiagonal : (V →ₗ[ℤ] V) →ₗ[ℤ] (ℕ → ℤ) where
  toFun u := fun n => (u (Finsupp.single n 1)) n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Native category Hom values are decoded through their native linear equivalence. -/
def diagonalCoefficients : F.obj V →ₗ[ℤ] (ℕ → ℤ) :=
  linearDiagonal.comp ModuleCat.homLinearEquiv.toLinearMap

/-- Diagonal coefficients modulo finite support are the actual detecting quotient. -/
def quotientReader : F.obj V ⟶ Q :=
  ModuleCat.ofHom diagonalCoefficients ≫ ModuleCat.ofHom finiteSupport.mkQ

/-- No nonzero constant function lies in the actual finite-support image. -/
theorem constant_quotient_ne_zero (a : ℤ) (ha : a ≠ 0) :
    finiteSupport.mkQ (fun _ : ℕ => a) ≠ 0 := by
  intro h
  have hm : (fun _ : ℕ => a) ∈ finiteSupport := (Submodule.Quotient.mk_eq_zero).mp h
  rcases hm with ⟨v, hv⟩
  let n := v.support.sup id + 1
  have hn : v n = a := congrFun hv n
  have hn' : n ∈ v.support := Finsupp.mem_support_iff.mpr (by rw [hn]; exact ha)
  have hb : n ≤ v.support.sup id := Finset.le_sup hn'
  dsimp [n] at hb
  omega

/-- The actual map from column i has only that diagonal coefficient. -/
theorem diagonalCoefficients_column (i : ℕ) (u : F.obj M) :
    diagonalCoefficients (F.map (basis i) u) =
      finiteIntoProduct (Finsupp.single i (u (Finsupp.single i 1))) := by
  funext n
  change ((F.map (basis i) u) (Finsupp.single n 1)) n =
    (Finsupp.single i (u (Finsupp.single i 1))) n
  rw [ModuleCat.ihom_map_apply]
  change (Finsupp.single i (u (Finsupp.single n 1))) n =
    (Finsupp.single i (u (Finsupp.single i 1))) n
  by_cases h : n = i
  · subst n
    rfl
  · simp [Finsupp.single_apply, h, h.symm]

/-- Every ORIGINAL Hom column map is killed by the quotient, with no codomain support premise. -/
theorem quotientReader_column (i : ℕ) : F.map (basis i) ≫ quotientReader = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  change finiteSupport.mkQ (diagonalCoefficients (F.map (basis i) u)) = 0
  apply (Submodule.Quotient.mk_eq_zero).mpr
  exact ⟨Finsupp.single i (u (Finsupp.single i 1)), (diagonalCoefficients_column i u).symm⟩

/-- The detecting reader of the original comparison target uses the actual R0 chart. -/
def targetReader : (F.rightDerived 0).obj (colimit X) ⟶ Q :=
  (F.rightDerivedZeroIsoSelf.app (colimit X)).hom ≫ F.map freeIso.hom ≫ quotientReader

abbrev comparison := (F.rightDerivedColimitComparison 0).app X

/-- The ORIGINAL canonical comparison is killed by the reader on every native injection. -/
theorem comparison_targetReader_zero : comparison ≫ targetReader = 0 := by
  apply colimit.hom_ext
  intro j
  rcases j with ⟨i⟩
  simp only [comp_zero]
  change colimit.ι (X ⋙ F.rightDerived 0) (Discrete.mk i) ≫
    (comparison ≫ ((F.rightDerivedZeroIsoSelf.app (colimit X)).hom ≫
      F.map freeIso.hom ≫ quotientReader)) = 0
  calc
    _ = (F.rightDerived 0).map (colimit.ι X (Discrete.mk i)) ≫
        ((F.rightDerivedZeroIsoSelf.app (colimit X)).hom ≫
          F.map freeIso.hom ≫ quotientReader) := by
      rw [← Category.assoc, F.rightDerivedColimitComparison_ι]
    _ = (F.rightDerivedZeroIsoSelf.app M).hom ≫
        (F.map (colimit.ι X (Discrete.mk i)) ≫ (F.map freeIso.hom ≫ quotientReader)) := by
      rw [← Category.assoc, (F.rightDerivedZeroIsoSelf).hom.naturality, Category.assoc]
    _ = (F.rightDerivedZeroIsoSelf.app M).hom ≫
        (F.map (colimit.ι X (Discrete.mk i) ≫ freeIso.hom) ≫ quotientReader) := by
      rw [F.map_comp, Category.assoc]
    _ = 0 := by rw [freeIso_injection, quotientReader_column, comp_zero]

/-- The original identity diagonal has unrestricted coefficient one at every index. -/
theorem diagonalCoefficients_identity : diagonalCoefficients (𝟙 V) = fun _ : ℕ => 1 := by
  funext n
  change (Finsupp.single n 1) n = 1
  simp

/-- The raw R0-unit class is detected before any cokernel class is decoded. -/
theorem targetReader_rawClass : targetReader rawClass = finiteSupport.mkQ (fun _ : ℕ => 1) := by
  change (F.toRightDerivedZero.app (colimit X) ≫
    ((F.rightDerivedZeroIsoSelf.app (colimit X)).hom ≫ F.map freeIso.hom ≫ quotientReader))
      diagonal = _
  rw [← Category.assoc, F.rightDerivedZeroIsoSelf_inv_hom_id_app, Category.id_comp]
  change quotientReader (F.map freeIso.hom diagonal) = _
  rw [ModuleCat.ihom_map_apply, diagonal_chart]
  change finiteSupport.mkQ (diagonalCoefficients (𝟙 V)) = _
  rw [diagonalCoefficients_identity]

/-- The actual published comparison cokernel receives the original raw class. -/
def cokernelClass : (F.rightDerivedColimitComparisonCokernel 0).obj X :=
  cokernel.π comparison rawClass

/-- Native cokernel descent, earned from the original injection equation. -/
def cokernelReader : (F.rightDerivedColimitComparisonCokernel 0).obj X ⟶ Q :=
  cokernel.desc comparison targetReader comparison_targetReader_zero

theorem cokernelClass_read :
    cokernelReader cokernelClass = finiteSupport.mkQ (fun _ : ℕ => 1) := by
  change (cokernel.π comparison ≫
    cokernel.desc comparison targetReader comparison_targetReader_zero) rawClass = _
  rw [cokernel.π_desc]
  exact targetReader_rawClass

/-- The native comparison cokernel contains a genuine original nonzero class. -/
theorem cokernelClass_ne_zero : cokernelClass ≠ 0 := by
  intro h
  apply constant_quotient_ne_zero 1 (by decide)
  calc
    _ = cokernelReader cokernelClass := cokernelClass_read.symm
    _ = cokernelReader 0 := congrArg cokernelReader h
    _ = 0 := cokernelReader.hom.map_zero

/-- The general additive canonical comparison need not be an epimorphism. -/
theorem comparison_not_epi : ¬ Epi comparison := by
  intro h
  letI : Epi comparison := h
  have hr : targetReader = 0 := (cancel_epi comparison).mp (by
    simpa only [comp_zero] using comparison_targetReader_zero)
  apply constant_quotient_ne_zero 1 (by decide)
  have hread := targetReader_rawClass
  rw [hr] at hread
  exact hread.symm

theorem comparison_not_isIso : ¬ IsIso comparison := by
  intro h
  letI : IsIso comparison := h
  exact comparison_not_epi (by infer_instance)

example : cokernelClass ≠ 0 := cokernelClass_ne_zero
example : ¬ Epi comparison ∧ ¬ IsIso comparison := ⟨comparison_not_epi, comparison_not_isIso⟩

end MathlibExtTest.InfiniteFreeHomColimitCokernel
