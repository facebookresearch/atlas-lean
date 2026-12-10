/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.MixedChainRegrading
public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.NativeBoundary
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public meta import Mathlib.Tactic.NormNum

/-!
# Bounded-above periodic completion with nonflat integer coefficients

The ground mixed chain is the actual degree-zero integer module Z/3,
with its zero B map. Native extension makes its cochain ground zero
in positive degrees. Its negative model has the literal product terms
and the earned zero mixed differential. The clients distinguish the
positive-tail localization kernel from the first/S kernel and check
the actual completed-product and even-shift comparisons. Flatness is
neither supplied nor required for these chain-level constructions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic

namespace MathlibExtTest.Algebra.Homology.WeightedPeriodicCompletionNonflatClients

private def ground (A : ModuleCat ℤ) : MixedComplex (ModuleCat ℤ) where
  underlying := (ChainComplex.single₀ (ModuleCat ℤ)).obj A
  B _ := 0
  B_sq _ := by simp
  B_b_zero := by simp
  anticomm _ := by simp

private theorem ground_d (A : ModuleCat ℤ) (a b : ℤ) :
    (MixedChainRegrading.regrade (ground A)).d a b = 0 := by
  change HomologicalComplex.extend.d (ground A).underlying
    (ComplexShape.embeddingDownNat.r a) (ComplexShape.embeddingDownNat.r b) = 0
  cases ha : ComplexShape.embeddingDownNat.r a <;>
    cases hb : ComplexShape.embeddingDownNat.r b <;>
      simp [HomologicalComplex.extend.d, ground, ChainComplex.single₀]

private theorem ground_epsilon (A : ModuleCat ℤ) : MixedChainRegrading.epsilon (ground A) = 0 := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro a b hab
  dsimp [MixedChainRegrading.epsilon]
  split <;> simp [ground]

private theorem raw_d (A : ModuleCat ℤ) (p n : ℤ) :
    differential (MixedChainRegrading.graded (ground A)) p n = 0 := by
  apply ModuleCat.hom_ext
  intro x
  funext i
  cases i <;>
    simp [differential, incoming, MixedChainRegrading.graded, ground_d, ground_epsilon]

private def negative (A : ModuleCat ℤ) (p : ℤ) :
    NegativeCyclicModel (MixedChainRegrading.graded (ground A)) p where
  complex := CochainComplex.of (fun n => term (MixedChainRegrading.graded (ground A)) p n)
    (fun _ => 0) (fun _ => by simp)
  termIso _ := Iso.refl _
  differential_eq n := by simp [CochainComplex.of_d, raw_d]

private abbrev Q := ModuleCat.of ℤ (ZMod 3)
private abbrev K := ground Q
private abbrev G := MixedChainRegrading.graded K
private def M (p : ℤ) : NegativeCyclicModel G p := negative Q p

private def oneAtZero : (MixedChainRegrading.regrade K).X 0 :=
  (MixedChainRegrading.degreeIso K 0).inv (1 : ZMod 3)

private def firstNegative : term G 1 0 :=
  Pi.single 0 ((eqToHom (by simp) : (MixedChainRegrading.regrade K).X 0 ⟶
    (G.weight (1 + (0 : ℤ))).X (0 - 2 * (0 : ℤ))) oneAtZero)

-- Actual coefficients are nonflat, rather than an assumed flat model with a torsion name.
example : ¬ Module.Flat ℤ (ZMod 3) := by
  intro h
  letI : Module.Flat ℤ (ZMod 3) := h
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 3)
    (IsRegular.of_ne_zero (show (3 : ℤ) ≠ 0 by norm_num))
  have hz : (3 : ℤ) • (1 : ZMod 3) = (3 : ℤ) • (0 : ZMod 3) := by norm_num
  exact one_ne_zero (hi hz)

-- Native extension earns the ground upper bound, for an actual nonzero torsion ground.
example (a : ℤ) (ha : 0 < a) : IsZero ((MixedChainRegrading.regrade K).X a) :=
  MixedChainRegrading.isZero_positive K a ha

example (p n : ℤ) : DiagonalCutoff.HasCutoff G p n :=
  MixedChainRegrading.diagonalCutoff K p n

example : IsZero (LaurentDifferential.factors G 0 0 (-1)) :=
  MixedChainRegrading.isZero_positive K 2 (by omega)

-- The full-product comparison retains the canonical forward inclusion in every actual degree.
example (p : ℤ) : (MixedChainRegrading.completedComparison K M p).hom = DiagonalCutoff.map M p :=
  MixedChainRegrading.completedComparison_hom K M p

example (p : ℤ) : LaurentDifferential.complex M p ≅ DiagonalCutoff.productComplex M p :=
  MixedChainRegrading.completedComparison K M p

-- Constant weights earn same-complex two-periodicity with the original cochain direction.
example (p : ℤ) : LaurentDifferential.complex M p ≅
    (shiftFunctor (CochainComplex (ModuleCat ℤ) ℤ) (2 : ℤ)).obj
      (LaurentDifferential.complex M p) :=
  MixedChainRegrading.periodicity K M p

-- Negative column zero goes to the positive Laurent exponent one at cochain degree two.
example : (PositiveTailKernel.insert G 0 2 firstNegative).val 1 =
    (PositiveTailKernel.factorIso G 0 2 0).hom (firstNegative 0) := by
  simpa using PositiveTailKernel.insert_apply G 0 2 0 firstNegative

example : (MixedChainRegrading.degreeIso K 0).hom
    ((PositiveTailKernel.insert G 0 2 firstNegative).val 1) = (1 : ZMod 3) := by
  calc
    _ = (MixedChainRegrading.degreeIso K 0).hom
        ((PositiveTailKernel.factorIso G 0 2 0).hom (firstNegative 0)) :=
      congrArg ((MixedChainRegrading.degreeIso K 0).hom)
        (by simpa using PositiveTailKernel.insert_apply G 0 2 0 firstNegative)
    _ = 1 := by
      simp [PositiveTailKernel.factorIso, firstNegative, oneAtZero,
        LaurentDifferential.factors, MixedChainRegrading.graded]

example : CyclicQuotient.project G 0 2 (PositiveTailKernel.insert G 0 2 firstNegative) = 0 :=
  ConcreteCategory.congr_hom (PositiveTailKernel.insert_project G 0 2) firstNegative

-- Exponent zero survives the cyclic quotient; it is not part of the positive-tail kernel.
example : CyclicQuotient.readFirst G 0 0 (CyclicQuotient.first G 0 0 oneAtZero) = oneAtZero :=
  ConcreteCategory.congr_hom (CyclicQuotient.first_readFirst G 0 0) oneAtZero

example : (PositiveTailKernel.sequence M 0).ShortExact :=
  PositiveTailKernel.sequence_shortExact M 0

example : (SBI.sequence M 0).ShortExact := SBI.sequence_shortExact M 0

example : (shiftFunctor (CochainComplex (ModuleCat ℤ) ℤ) (-2 : ℤ)).obj (M 1).complex ≅
    kernel (CyclicQuotient.projection M 0) := PositiveTailKernel.kernelIso M 0

-- The native connecting naturality is instantiated on the actual localization sequence.
example (n : ℤ) : PositiveTailKernel.boundary M 0 n ≫
    homologyMap (𝟙 (PositiveTailKernel.sequence M 0)).τ₁ (n + 1) =
      homologyMap (𝟙 (PositiveTailKernel.sequence M 0)).τ₃ n ≫ PositiveTailKernel.boundary M 0 n :=
  NativeBoundary.localization_naturality M M 0 n (𝟙 _)

end MathlibExtTest.Algebra.Homology.WeightedPeriodicCompletionNonflatClients
