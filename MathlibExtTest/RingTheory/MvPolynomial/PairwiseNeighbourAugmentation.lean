/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.MvPolynomial.PairwiseNeighbourAugmentation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.FinCases

/-!
A pair of independent square-zero elements in iterated dual numbers over `ZMod 2` is a
based pairwise-neighbour tuple in one coordinate direction. The product of the two actual
block coordinates in the universal quotient is nonzero and belongs to the square of the
augmentation kernel, whose cube is zero.
-/

noncomputable section

open PairwiseNeighbour

namespace PairwiseNeighbourAugmentationTest

section Abstract

variable {R : Type*} [CommRing R] {k : ℕ} {ι : Type*}

example (b : Fin k) (i : ι) (r : R) :
    augmentation R k ι (algebraMap R (CoordinateRing R k ι) r + coord R b i) = r := by simp

example (b : Fin k) (i : ι) :
    coord R b i ∈ RingHom.ker (augmentation R k ι).toRingHom := by
  rw [ker_augmentation_eq_span]
  exact Ideal.subset_span ⟨(b, i), rfl⟩

example : RingHom.ker (augmentation R k ι).toRingHom ^ (k + 1) = ⊥ :=
  ker_augmentation_pow_eq_bot R k ι

example : RingHom.ker (augmentation R 0 ℕ).toRingHom = ⊥ := by
  rw [ker_augmentation_eq_span]
  apply bot_unique (Ideal.span_le.mpr ?_)
  rintro _ ⟨⟨block, _⟩, _⟩
  exact block.elim0

end Abstract

section TwoBlocks

open scoped DualNumber

private abbrev Base := ZMod 2
private abbrev Inner := DualNumber Base
private abbrev Target := DualNumber Inner
private abbrev Q := CoordinateRing Base 2 Unit

private def innerEpsilon : Inner := TrivSqZeroExt.inr 1
private def epsilon : Target := TrivSqZeroExt.inl innerEpsilon
private def eta : Target := TrivSqZeroExt.inr 1

private theorem epsilon_sq : epsilon * epsilon = 0 := by
  have hinner : innerEpsilon * innerEpsilon = 0 := TrivSqZeroExt.inr_mul_inr Base _ _
  calc
    epsilon * epsilon = (TrivSqZeroExt.inl (innerEpsilon * innerEpsilon) : Target) :=
      TrivSqZeroExt.inl_mul_inl Inner innerEpsilon innerEpsilon
    _ = 0 := by rw [hinner, TrivSqZeroExt.inl_zero]

private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem product_ne_zero : epsilon * eta ≠ 0 := by
  rw [epsilon, eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  intro h
  have h' := congrArg (fun z : Target ↦ TrivSqZeroExt.snd (TrivSqZeroExt.snd z)) h
  simp [innerEpsilon] at h'

private theorem twice_zero (z : Target) : z + z = 0 := by
  rw [← two_mul, show (2 : Target) = 0 from rfl, zero_mul]

private def point : Fin 3 → Unit → Target :=
  Fin.cases (fun _ ↦ 0) (fun block _ ↦ if block = 0 then epsilon else eta)

private theorem point_isBasedPairwise : IsBasedPairwise point := by
  refine isBasedPairwise_iff.mpr ⟨fun _ ↦ rfl, ?_, ?_⟩
  · intro block i j
    fin_cases block
    · exact epsilon_sq
    · exact eta_sq
  · intro b c _ i j
    cases i
    cases j
    exact twice_zero _

private def evaluate : Q →ₐ[Base] Target := lift (R := Base) point_isBasedPairwise

private def x : Q := coord Base (0 : Fin 2) ()
private def y : Q := coord Base (1 : Fin 2) ()

private theorem evaluate_x : evaluate x = epsilon := lift_coord _ 0 ()
private theorem evaluate_y : evaluate y = eta := lift_coord _ 1 ()

example : augmentation Base 2 Unit (x * y) = 0 := by simp [x, y]

private theorem xy_ne_zero : x * y ≠ 0 := by
  intro hxy
  have h := congrArg (fun q : Q ↦ evaluate q) hxy
  rw [map_mul, evaluate_x, evaluate_y, map_zero] at h
  exact product_ne_zero h

example : RingHom.ker (augmentation Base 2 Unit).toRingHom ^ 2 ≠ ⊥ := by
  have hx : x ∈ RingHom.ker (augmentation Base 2 Unit).toRingHom :=
    RingHom.mem_ker.mpr (augmentation_coord Base 2 Unit 0 ())
  have hy : y ∈ RingHom.ker (augmentation Base 2 Unit).toRingHom :=
    RingHom.mem_ker.mpr (augmentation_coord Base 2 Unit 1 ())
  have hxy : x * y ∈ RingHom.ker (augmentation Base 2 Unit).toRingHom ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hx hy
  intro h
  rw [h] at hxy
  exact xy_ne_zero (Ideal.mem_bot.mp hxy)

example : RingHom.ker (augmentation Base 2 Unit).toRingHom ^ 3 = ⊥ :=
  ker_augmentation_pow_eq_bot Base 2 Unit

end TwoBlocks

end PairwiseNeighbourAugmentationTest
