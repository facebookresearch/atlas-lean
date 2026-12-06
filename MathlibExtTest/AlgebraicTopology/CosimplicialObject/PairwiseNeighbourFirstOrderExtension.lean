/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderExtension

/-!
The two block coordinates in one direction give independent vectors over `ℤ`.
Scalar `7` and coefficients `2` and `3` are preserved by the two comparison maps.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourFirstOrderExtensionTest

private abbrev Index := Fin 2 × Unit
private abbrev Q := TruncatedCoordinateRing ℤ Unit 1 ⦋2⦌
private abbrev E := TrivSqZeroExt ℤ (Index →₀ ℤ)
private def x : Q := truncation ℤ Unit 1 ⦋2⦌ (coord ℤ (0 : Fin 2) ())
private def y : Q := truncation ℤ Unit 1 ⦋2⦌ (coord ℤ (1 : Fin 2) ())
private def e₀ : E := TrivSqZeroExt.inr (Finsupp.single ((0 : Fin 2), ()) 1)
private def e₁ : E := TrivSqZeroExt.inr (Finsupp.single ((1 : Fin 2), ()) 1)
private def comparison : Q ≃ₐ[ℤ] E := firstOrderSquareZeroEquiv ℤ Unit ⦋2⦌

example : comparison x = e₀ := firstOrderToSquareZero_coord ℤ Unit ⦋2⦌ 0 ()
example : comparison y = e₁ := firstOrderToSquareZero_coord ℤ Unit ⦋2⦌ 1 ()
example : comparison.symm e₀ = x := squareZeroToFirstOrder_single ℤ Unit ⦋2⦌ 0 ()
example : comparison.symm e₁ = y := squareZeroToFirstOrder_single ℤ Unit ⦋2⦌ 1 ()

example : e₀ ≠ e₁ := by
  intro h
  have hc := congrArg (fun e : E ↦ e.snd (0, ())) h
  simp [e₀, e₁] at hc

example : e₀ * e₁ = 0 := TrivSqZeroExt.inr_mul_inr ℤ _ _
example : x * y = 0 := firstOrder_coord_mul ℤ Unit ⦋2⦌ 0 1 () ()

private def p : Q := algebraMap ℤ Q 7 + (2 : ℤ) • x + (3 : ℤ) • y
private def c : E := algebraMap ℤ E 7 + (2 : ℤ) • e₀ + (3 : ℤ) • e₁

private theorem forward : comparison p = c := by
  have hx : comparison x = e₀ := firstOrderToSquareZero_coord ℤ Unit ⦋2⦌ 0 ()
  have hy : comparison y = e₁ := firstOrderToSquareZero_coord ℤ Unit ⦋2⦌ 1 ()
  simp only [p, c, map_add, map_smul, AlgEquiv.commutes, hx, hy]

example : comparison.symm c = p := by rw [← forward, AlgEquiv.symm_apply_apply]
example : (comparison p).fst = 7 := by rw [forward]; rfl
example : (comparison p).snd (0, ()) = 2 := by
  rw [forward]
  simp only [c, e₀, e₁, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr]
  simp
example : (comparison p).snd (1, ()) = 3 := by
  rw [forward]
  simp only [c, e₀, e₁, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inr]
  simp

example (a : CoordinateRing ℤ 2 Unit) :
    (comparison (truncation ℤ Unit 1 ⦋2⦌ a)).fst = augmentation ℤ 2 Unit a :=
  AlgHom.congr_fun (fst_comp_firstOrderSquareZeroEquiv ℤ Unit ⦋2⦌) a

end PairwiseNeighbourFirstOrderExtensionTest
