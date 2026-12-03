/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.AcyclicResolutionLinearCupSign
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Nonzero parity controls for triangular cup normalization

The integer multiplication pairing has normalized odd/odd value minus six,
whereas mixed and even/even degrees have value six. A second pairing over ZMod6
has input/output carrier universes one and two: its odd/odd value is four,
distinct from the unsigned value two, and its mixed-degree value is two.
The normalization compatibility is proved from the actual scalar and pairing
values before applying the sign laws. No result is supplied as a hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.ProjectiveResolution

namespace MathlibExtTest.AcyclicResolutionCupSign

private abbrev intCup : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ := LinearMap.mul ℤ ℤ

private lemma int_odd : (-6 : ℤ) = -intCup 2 3 := by
  have h : acyclicResolutionNormalizationSign (1 + 1) • (-6 : ℤ) =
      intCup (acyclicResolutionNormalizationSign 1 • (2 : ℤ))
        (acyclicResolutionNormalizationSign 1 • (3 : ℤ)) := by
    norm_num [acyclicResolutionNormalizationSign_closed, intCup, zsmul_eq_mul]
  have hz := bilinearCup_normalization_sign intCup 1 1 2 3 (-6) h
  have hs : (-1 : ℤ) ^ ((1 : ℕ) * 1) = -1 := by norm_num
  rw [hs, neg_one_smul] at hz
  exact hz

private lemma int_mixed : (6 : ℤ) = intCup 2 3 := by
  have h : acyclicResolutionNormalizationSign (1 + 2) • (6 : ℤ) =
      intCup (acyclicResolutionNormalizationSign 1 • (2 : ℤ))
        (acyclicResolutionNormalizationSign 2 • (3 : ℤ)) := by
    norm_num [acyclicResolutionNormalizationSign_closed, intCup, zsmul_eq_mul]
  have hz := bilinearCup_normalization_sign intCup 1 2 2 3 6 h
  have hs : (-1 : ℤ) ^ ((1 : ℕ) * 2) = 1 := by norm_num
  rw [hs, one_smul] at hz
  exact hz

private lemma int_even : (6 : ℤ) = intCup 2 3 := by
  have h : acyclicResolutionNormalizationSign (2 + 2) • (6 : ℤ) =
      intCup (acyclicResolutionNormalizationSign 2 • (2 : ℤ))
        (acyclicResolutionNormalizationSign 2 • (3 : ℤ)) := by
    norm_num [acyclicResolutionNormalizationSign_closed, intCup, zsmul_eq_mul]
  have hz := bilinearCup_normalization_sign intCup 2 2 2 3 6 h
  have hs : (-1 : ℤ) ^ ((2 : ℕ) * 2) = 1 := by norm_num
  rw [hs, one_smul] at hz
  exact hz

example : acyclicResolutionNormalizationExponent (2 + 3) = 15 := by
  rw [acyclicResolutionNormalizationExponent_add]
  norm_num [acyclicResolutionNormalizationExponent]

example : acyclicResolutionNormalizationSign (2 + 3) = -1 := by
  rw [acyclicResolutionNormalizationSign_add]
  norm_num [acyclicResolutionNormalizationSign_closed]

example : (-6 : ℤ) = -intCup 2 3 ∧ (-6 : ℤ) ≠ intCup 2 3 :=
  ⟨int_odd, by norm_num [intCup]⟩

example : (6 : ℤ) = intCup 2 3 ∧ (6 : ℤ) ≠ 0 := ⟨int_mixed, by decide⟩

example : (6 : ℤ) = intCup 2 3 := int_even

private abbrev R := ZMod 6
private abbrev A := ULift.{1} R
private abbrev D := ULift.{2} R
private def aDown : A ≃ₗ[R] R := ULift.moduleEquiv
private def dDown : D ≃ₗ[R] R := ULift.moduleEquiv

private def liftedCup : A →ₗ[R] R →ₗ[R] D :=
  ((LinearMap.mul R R).compr₂ dDown.symm.toLinearMap).comp aDown.toLinearMap

private lemma liftedCup_value (x : A) (y : R) : (liftedCup x y).down = x.down * y := rfl

private lemma lifted_odd : (⟨4⟩ : D) = -liftedCup (⟨1⟩ : A) (2 : R) := by
  have h : acyclicResolutionNormalizationSign (1 + 1) • (⟨4⟩ : D) =
      liftedCup (acyclicResolutionNormalizationSign 1 • (⟨1⟩ : A))
        (acyclicResolutionNormalizationSign 1 • (2 : R)) := by
    have hs : acyclicResolutionNormalizationSign 1 = -1 := by
      norm_num [acyclicResolutionNormalizationSign_closed]
    have ht : acyclicResolutionNormalizationSign 2 = -1 := by
      norm_num [acyclicResolutionNormalizationSign_closed]
    rw [show (1 : ℕ) + 1 = 2 by decide, ht, hs, neg_one_smul, neg_one_smul, neg_one_smul]
    apply ULift.ext
    change -(4 : R) = -(1 : R) * -(2 : R)
    decide
  have hz := linearCup_normalization_sign liftedCup 1 1 (⟨1⟩ : A) (2 : R) (⟨4⟩ : D) h
  have hs : (-1 : ℤ) ^ ((1 : ℕ) * 1) = -1 := by norm_num
  rw [hs, neg_one_smul] at hz
  exact hz

private lemma lifted_mixed : (⟨2⟩ : D) = liftedCup (⟨1⟩ : A) (2 : R) := by
  have h : acyclicResolutionNormalizationSign (1 + 2) • (⟨2⟩ : D) =
      liftedCup (acyclicResolutionNormalizationSign 1 • (⟨1⟩ : A))
        (acyclicResolutionNormalizationSign 2 • (2 : R)) := by
    have hs : acyclicResolutionNormalizationSign 1 = -1 := by
      norm_num [acyclicResolutionNormalizationSign_closed]
    have ht : acyclicResolutionNormalizationSign 2 = -1 := by
      norm_num [acyclicResolutionNormalizationSign_closed]
    have hu : acyclicResolutionNormalizationSign 3 = 1 := by
      norm_num [acyclicResolutionNormalizationSign_closed]
    rw [show (1 : ℕ) + 2 = 3 by decide, hu, hs, ht, one_smul, neg_one_smul, neg_one_smul]
    apply ULift.ext
    change (2 : R) = -(1 : R) * -(2 : R)
    decide
  have hz := linearCup_normalization_sign liftedCup 1 2 (⟨1⟩ : A) (2 : R) (⟨2⟩ : D) h
  have hs : (-1 : ℤ) ^ ((1 : ℕ) * 2) = 1 := by norm_num
  rw [hs, one_smul] at hz
  exact hz

private def tripleOutput : D →ₗ[R] D := (3 : R) • LinearMap.id

example : (⟨4⟩ : D) = -liftedCup (⟨1⟩ : A) (2 : R) := lifted_odd

example : (⟨4⟩ : D) ≠ 0 ∧ (⟨4⟩ : D) ≠ liftedCup (⟨1⟩ : A) (2 : R) := by
  constructor
  · intro h
    have hz := congrArg ULift.down h
    exact (by decide : (4 : R) ≠ 0) hz
  · intro h
    have hz := congrArg ULift.down h
    change (4 : R) = (1 : R) * 2 at hz
    exact (by decide : (4 : R) ≠ (1 : R) * 2) hz

example : (⟨2⟩ : D) = liftedCup (⟨1⟩ : A) (2 : R) ∧ (⟨2⟩ : D) ≠ 0 := by
  refine ⟨lifted_mixed, ?_⟩
  intro h
  exact (by decide : (2 : R) ≠ 0) (congrArg ULift.down h)

example : tripleOutput (⟨4⟩ : D) = 0 := by
  apply ULift.ext
  change (3 : R) * (4 : R) = 0
  decide

end MathlibExtTest.AcyclicResolutionCupSign
