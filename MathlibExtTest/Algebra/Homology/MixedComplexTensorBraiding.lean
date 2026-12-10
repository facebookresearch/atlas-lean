/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.TensorBraiding
public import MathlibExtTest.Algebra.Homology.MixedComplexTensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Positive-degree and nonflat clients of signed mixed tensor interchange

The original ZMod4 fixture detects the degree `(1,1)` Koszul sign as 3.
An unsigned swap on the same native degree objects fails the mixed square
at degree one: its two independent readers are 1 and 3. The constructed
signed interchange commutes with B and remains defined on the nonflat
ZMod2 coefficient fixture.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open scoped TensorProduct
open MixedComplexTensorTests

namespace MixedComplexTensorBraidingTests

abbrev swap := MixedComplex.tensorBraiding M M

/-- A positive-positive tensor class detects the actual Koszul swap sign. -/
theorem read_signed_odd_pair :
    reader 1 1 2 (swap.hom.underlying.f 2 (element 1 1 2 (by decide) 1 1)) = 3 := by
  have h := MixedComplex.tensorBraiding_ι_assoc M M 1 1 2 (by decide) (reader 1 1 2)
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  norm_num [element, ι_reader, ModuleCat.comp_apply, HomologicalComplex.ComplexShape.σ_down_ℕ,
    ModuleCat.MonoidalCategory.braiding_hom_apply] at hx ⊢
  exact hx

/-- Two actual signed swaps recover the original positive-degree class. -/
theorem read_signed_swap_twice :
    reader 1 1 2 (swap.hom.underlying.f 2
      (swap.hom.underlying.f 2 (element 1 1 2 (by decide) 1 1))) = 1 := by
  have h := MixedComplex.tensorBraiding_symmetry M M
  have hc := congrArg (fun f => f.underlying.f 2) h
  have hx := congrArg (fun f => f (element 1 1 2 (by decide) 1 1)) hc
  have hr := congrArg (fun x => reader 1 1 2 x) hx
  simpa [ModuleCat.comp_apply, MixedComplex.comp_underlying,
    HomologicalComplex.comp_f, MixedComplex.id_underlying, HomologicalComplex.id_f] using hr

/-- An unsigned comparison uses the original braiding and summands, but
omits the actual degree-dependent sign and is not a mixed map. -/
def unsignedSwap (n : ℕ) : T.underlying.X n ⟶ T.underlying.X n :=
  HomologicalComplex.mapBifunctorDesc (fun p q h =>
    (β_ (M.underlying.X p) (M.underlying.X q)).hom ≫
      HomologicalComplex.ιTensorObj M.underlying M.underlying q p n
        (by have hpq : p + q = n := h; omega))

@[reassoc] theorem ι_unsignedSwap (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj M.underlying M.underlying p q n h ≫ unsignedSwap n =
      (β_ (M.underlying.X p) (M.underlying.X q)).hom ≫
        HomologicalComplex.ιTensorObj M.underlying M.underlying q p n (by omega) :=
  HomologicalComplex.ι_mapBifunctorDesc _ _ _ _

theorem read_unsigned_then_B :
    reader 1 1 2 (T.B 1 (unsignedSwap 1 (element 1 0 1 rfl 1 1))) = 1 := by
  have h := ι_unsignedSwap_assoc 1 0 1 rfl (T.B 1 ≫ reader 1 1 2)
  rw [Category.assoc, MixedComplex.tensorObj_B_ι_assoc] at h
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  simpa [element, ι_reader, periodic_B_one, periodic_B_zero, MixedComplex.tensorSign,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] using hx

theorem read_B_then_unsigned :
    reader 1 1 2 (unsignedSwap 2 (T.B 1 (element 1 0 1 rfl 1 1))) = 3 := by
  have h := MixedComplex.tensorObj_B_ι_assoc M M 1 0 1 rfl (unsignedSwap 2 ≫ reader 1 1 2)
  rw [Category.assoc, ι_unsignedSwap_assoc] at h
  have hx := congrArg (fun f => f ((1 : R) ⊗ₜ[R] (1 : R))) h
  norm_num [element, ι_reader, periodic_B_one, periodic_B_zero, MixedComplex.tensorSign,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] at hx ⊢
  exact hx

/-- Removing the sign fails the actual mixed square in positive degree. -/
theorem unsignedSwap_not_mixed : unsignedSwap 1 ≫ T.B 1 ≠ T.B 1 ≫ unsignedSwap 2 := by
  intro h
  have hx := congrArg (fun f => f (element 1 0 1 rfl 1 1)) h
  have hr := congrArg (fun x => reader 1 1 2 x) hx
  simp only [ModuleCat.comp_apply, read_unsigned_then_B, read_B_then_unsigned] at hr
  norm_num at hr

/-- The constructed signed swap has the genuine positive-degree B square. -/
theorem signedSwap_mixed_square :
    swap.hom.underlying.f 1 ≫ T.B 1 = T.B 1 ≫ swap.hom.underlying.f 2 :=
  swap.hom.comm_B 1

local instance : Algebra R (ZMod 2) := MixedComplexTensorTests.modFourToTwo.toAlgebra

/-- Signed interchange retains the independently decoded nonflat coefficient
class; it does not require the coefficient to be flat. -/
theorem nonflat_signed_swap_readback :
    readerTwo 0 ((MixedComplex.tensorBraiding Ktwo Ktwo).hom.underlying.f 0 nonflatClass) = 1 := by
  have h := MixedComplex.tensorBraiding_ι_assoc Ktwo Ktwo 0 0 0 rfl (readerTwo 0)
  have hx := congrArg (fun f => f ((1 : ZMod 2) ⊗ₜ[R] (1 : ZMod 2))) h
  simpa [nonflatClass, readerTwo, HomologicalComplex.ComplexShape.σ_down_ℕ,
    HomologicalComplex.ι_mapBifunctorDesc, multiplyTwoTensor_tmul,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] using hx

example : reader 1 1 2 (swap.hom.underlying.f 2 (element 1 1 2 (by decide) 1 1)) = 3 :=
  read_signed_odd_pair
example : reader 1 1 2 (swap.hom.underlying.f 2
    (swap.hom.underlying.f 2 (element 1 1 2 (by decide) 1 1))) = 1 := read_signed_swap_twice
example : unsignedSwap 1 ≫ T.B 1 ≠ T.B 1 ≫ unsignedSwap 2 := unsignedSwap_not_mixed
example : swap.hom.underlying.f 1 ≫ T.B 1 = T.B 1 ≫ swap.hom.underlying.f 2 := signedSwap_mixed_square
example : readerTwo 0 ((MixedComplex.tensorBraiding Ktwo Ktwo).hom.underlying.f 0 nonflatClass) = 1 :=
  nonflat_signed_swap_readback

end MixedComplexTensorBraidingTests
