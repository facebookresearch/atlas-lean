/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import OpenConjectures.NumberTheory.ErdosProblem1206Question1.Statement
import OpenConjectures.NumberTheory.ErdosProblem279.Statement
import OpenConjectures.NumberTheory.ErdosProblem307.Statement
import OpenConjectures.NumberTheory.ErdosProblem322.Statement
import OpenConjectures.NumberTheory.ErdosProblem349ThreeHalvesParity.Statement
import OpenConjectures.NumberTheory.ErdosProblem479.Statement
import OpenConjectures.NumberTheory.ErdosProblem699.Statement
import OpenConjectures.NumberTheory.ErdosShiftedBinarySeriesTranscendence.Statement
import OpenConjectures.NumberTheory.FactorialResidueAsymptotic.Statement
import OpenConjectures.NumberTheory.FermatNumbersCompositeBeyondFour.Statement
import OpenConjectures.NumberTheory.FiniteB3ExtremalAsymptotic.Statement
import OpenConjectures.NumberTheory.FourExponentialsConjecture.Statement
import OpenConjectures.NumberTheory.GrimmConjecture.Statement
import OpenConjectures.NumberTheory.InfinitelyManyFactorialPrimes.Statement
import OpenConjectures.NumberTheory.InfinitelyManyPerfectNumbers.Statement
import OpenConjectures.NumberTheory.InfinitelyManyPrimitiveWeirdNumbers.Statement
import OpenConjectures.NumberTheory.KummerVandiverConjecture.Statement
import OpenConjectures.NumberTheory.Kurepa.Statement
import OpenConjectures.NumberTheory.LittlewoodConjecture.Statement
import OpenConjectures.NumberTheory.LogPiIrrationality.Statement
import OpenConjectures.NumberTheory.MahlerThreeHalvesConjecture.Statement
import OpenConjectures.NumberTheory.MersenneDivisorSumDoublingRatio.Statement
import OpenConjectures.NumberTheory.OddWeirdNumberExistence.Statement
import OpenConjectures.NumberTheory.OeisA114137EveryOddGap.Statement
import OpenConjectures.NumberTheory.OeisA11545GalperinInterval.Statement
import OpenConjectures.NumberTheory.PrimeGapMeanSquareBound.Statement
import OpenConjectures.NumberTheory.PrimeLcmInequality.Statement
import OpenConjectures.NumberTheory.PrimeTripletInfinitude.Statement
import OpenConjectures.NumberTheory.PrimeTwoThreePowerForms.Statement
import OpenConjectures.NumberTheory.RealQuadraticClassNumberOne.Statement
import OpenConjectures.NumberTheory.RiemannZetaValues.Statement
import OpenConjectures.NumberTheory.SelfridgeFermatFactorCounts.Statement
import OpenConjectures.NumberTheory.SelfridgeSmallestSierpinski.Statement
import OpenConjectures.NumberTheory.SexyPrimeConjecture.Statement
import OpenConjectures.NumberTheory.ShiftedConsecutiveProductDivisibility.Statement
import OpenConjectures.NumberTheory.SquareSetSumsetPowerGrowth.Statement
import OpenConjectures.NumberTheory.SuranyiFactorialEquation.Statement
import OpenConjectures.NumberTheory.TotientSeriesIrrationality.Statement

/-! Reference-expression and client checks; these do not prove the conjectures. -/


namespace MappedNumberTheoryInterfaces.ErdosProblem1206Question1

open OpenConjectures.NumberTheory.ErdosProblem1206Question1

example (A : Set ℕ) : IsSidon A ↔ ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁) := by
  unfold IsSidon
  constructor
  · intro h i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    exact h i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ hsum
  · intro h a ha b hb c hc d hd hsum
    exact h a ha c hc b hb d hd hsum

example : conjecture ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
    S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
    IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ) := Iff.rfl

end MappedNumberTheoryInterfaces.ErdosProblem1206Question1


namespace MappedNumberTheoryInterfaces.ErdosProblem279

open OpenConjectures.NumberTheory.ErdosProblem279

example : conjecture ↔ ∀ k : Nat, k ≥ 3 →
    ∃ a : Nat → Nat, ∃ N : Nat, (∀ p : Nat, p.Prime → a p < p) ∧
    ∀ n ≥ N, ∃ p : Nat, ∃ t ≥ k, p.Prime ∧ n = a p + t * p := by
  unfold conjecture
  constructor
  · intro h k hk
    obtain ⟨a, ha, N, hN⟩ := h k hk
    refine ⟨a, N, ha, fun n hn => ?_⟩
    obtain ⟨p, t, hp, ht, he⟩ := hN n hn
    exact ⟨p, t, ht, hp, he⟩
  · intro h k hk
    obtain ⟨a, N, ha, hN⟩ := h k hk
    refine ⟨a, ha, N, fun n hn => ?_⟩
    obtain ⟨p, t, ht, hp, he⟩ := hN n hn
    exact ⟨p, t, hp, ht, he⟩

end MappedNumberTheoryInterfaces.ErdosProblem279


namespace MappedNumberTheoryInterfaces.ErdosProblem307

open OpenConjectures.NumberTheory.ErdosProblem307

example : conjecture ↔ ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  unfold conjecture
  constructor <;> rintro ⟨P, Q, hP, hQ, h⟩ <;> exact ⟨P, Q, hP, hQ, h.symm⟩

end MappedNumberTheoryInterfaces.ErdosProblem307


namespace MappedNumberTheoryInterfaces.ErdosProblem322

open OpenConjectures.NumberTheory.ErdosProblem322

example : conjecture ↔ ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite := Iff.rfl

end MappedNumberTheoryInterfaces.ErdosProblem322


namespace MappedNumberTheoryInterfaces.ErdosProblem349ThreeHalvesParity

open OpenConjectures.NumberTheory.ErdosProblem349ThreeHalvesParity

example : oddInfinitelyOften ↔ {n : ℕ | Odd ⌊(3/2 : ℝ) ^ n⌋}.Infinite := Iff.rfl

example : evenInfinitelyOften ↔ {n : ℕ | Even ⌊(3/2 : ℝ) ^ n⌋}.Infinite := Iff.rfl

end MappedNumberTheoryInterfaces.ErdosProblem349ThreeHalvesParity


namespace MappedNumberTheoryInterfaces.FactorialResidueAsymptotic

open OpenConjectures.NumberTheory.FactorialResidueAsymptotic

example : conjecture ↔ Filter.Tendsto
    (fun p : ℕ => (((Finset.Ico 1 p).image (fun k => Nat.factorial k % p)).card : ℝ) / p)
    (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})
    (nhds (1 - 1 / Real.exp 1)) := Iff.rfl

end MappedNumberTheoryInterfaces.FactorialResidueAsymptotic


namespace MappedNumberTheoryInterfaces.FermatNumbersCompositeBeyondFour

open OpenConjectures.NumberTheory.FermatNumbersCompositeBeyondFour

example : conjecture ↔ ∀ n > 4, ¬ _root_.Prime n.fermatNumber := by
  unfold conjecture
  simp only [Nat.prime_iff, gt_iff_lt]

end MappedNumberTheoryInterfaces.FermatNumbersCompositeBeyondFour


namespace MappedNumberTheoryInterfaces.FiniteB3ExtremalAsymptotic

open OpenConjectures.NumberTheory.FiniteB3ExtremalAsymptotic

open Asymptotics in
open scoped Classical in
example : conjecture ↔ (fun N : ℕ ↦ ((((Finset.Icc 1 N).powerset.filter (fun A ↦
      ∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂)).sup Finset.card : ℕ) : ℝ))
    ~[Filter.atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := Iff.rfl

end MappedNumberTheoryInterfaces.FiniteB3ExtremalAsymptotic


namespace MappedNumberTheoryInterfaces.GrimmConjecture

open OpenConjectures.NumberTheory.GrimmConjecture

example : conjecture ↔ ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
    (∀ i : Fin k, 1 < n + i ∧ ¬ (n + i).Prime) →
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ (n + i) := Iff.rfl

end MappedNumberTheoryInterfaces.GrimmConjecture


namespace MappedNumberTheoryInterfaces.InfinitelyManyPrimitiveWeirdNumbers

open OpenConjectures.NumberTheory.InfinitelyManyPrimitiveWeirdNumbers

private def upstreamPrimitiveWeird (n : ℕ) := n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird

example : conjecture ↔ Set.Infinite {n : ℕ | upstreamPrimitiveWeird n} := Iff.rfl

end MappedNumberTheoryInterfaces.InfinitelyManyPrimitiveWeirdNumbers


namespace MappedNumberTheoryInterfaces.Kurepa

open OpenConjectures.NumberTheory.Kurepa

example : kurepaConjecture ↔ ∀ n : ℕ, 2 < n → (∑ m ∈ Finset.range n, m.factorial) % n ≠ 0 := Iff.rfl

example : kurepaPrime ↔ ∀ p : ℕ, 2 < p → p.Prime → (∑ m ∈ Finset.range p, m.factorial) % p ≠ 0 := Iff.rfl

end MappedNumberTheoryInterfaces.Kurepa


namespace MappedNumberTheoryInterfaces.MahlerThreeHalvesConjecture

open OpenConjectures.NumberTheory.MahlerThreeHalvesConjecture

example (ξ : ℝ) : IsZNumber ξ ↔
    0 < ξ ∧ ∀ n : ℕ, 1 ≤ n → Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2 := Iff.rfl

example : conjecture ↔ ∀ x : ℝ, IsZNumber x → False := by
  unfold conjecture
  exact not_exists

end MappedNumberTheoryInterfaces.MahlerThreeHalvesConjecture


namespace MappedNumberTheoryInterfaces.MersenneDivisorSumDoublingRatio

open OpenConjectures.NumberTheory.MersenneDivisorSumDoublingRatio

example (n : ℕ) : mersenneDivisorSum n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ k - 1) := by
  unfold mersenneDivisorSum
  simp only [ArithmeticFunction.sigma_zero_apply]

open Filter in
example : conjecture ↔ Tendsto
    (fun n : ℕ =>
      ((∑ k ∈ Finset.Icc 1 (2 * n), ArithmeticFunction.sigma 0 (2 ^ k - 1) : ℕ) : ℝ) /
      ((∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 0 (2 ^ k - 1) : ℕ) : ℝ))
    atTop atTop := by
  simp only [conjecture, mersenneDivisorSum, ArithmeticFunction.sigma_zero_apply]

end MappedNumberTheoryInterfaces.MersenneDivisorSumDoublingRatio


namespace MappedNumberTheoryInterfaces.PrimeGapMeanSquareBound

open OpenConjectures.NumberTheory.PrimeGapMeanSquareBound

open Asymptotics in
example : conjecture ↔ (fun N : ℕ => ∑ n ∈ Finset.range N, ((primeGap n : ℝ)) ^ 2)
    =O[Filter.atTop] fun N : ℕ => (N : ℝ) * (Real.log N) ^ 2 := by
  unfold conjecture
  simp only [Nat.cast_sum, Nat.cast_pow]

example (n : ℕ) : primeGap n = (n + 1).nth Nat.Prime - n.nth Nat.Prime := rfl

open Filter Real Asymptotics in
example : conjecture ↔
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop]
      fun N => N * (log N)^2 := by
  simp only [conjecture, Nat.cast_sum, Nat.cast_pow]

end MappedNumberTheoryInterfaces.PrimeGapMeanSquareBound


namespace MappedNumberTheoryInterfaces.PrimeLcmInequality

open OpenConjectures.NumberTheory.PrimeLcmInequality

example : conjecture ↔ ∀ k : ℕ,
    (Finset.Icc 1 ((k + 1).nth _root_.Prime - 1)).lcm id
      < k.nth _root_.Prime * (Finset.Icc 1 (k.nth _root_.Prime)).lcm id := by
  have h : (Nat.Prime : ℕ → Prop) = _root_.Prime := funext fun _ => propext Nat.prime_iff
  unfold conjecture
  rw [h]
  rfl

end MappedNumberTheoryInterfaces.PrimeLcmInequality


namespace MappedNumberTheoryInterfaces.PrimeTripletInfinitude

open OpenConjectures.NumberTheory.PrimeTripletInfinitude

example : conjecture ↔ {p : ℕ | _root_.Prime p ∧ (_root_.Prime (p + 2) ∨ _root_.Prime (p + 4)) ∧
    _root_.Prime (p + 6)}.Infinite := by
  unfold conjecture
  simp only [Nat.prime_iff]

end MappedNumberTheoryInterfaces.PrimeTripletInfinitude


namespace MappedNumberTheoryInterfaces.PrimeTwoThreePowerForms

open OpenConjectures.NumberTheory.PrimeTwoThreePowerForms

example : twoPowerConjecture ↔ Set.Infinite {p : ℕ | ∃ q k, p.Prime ∧ q.Prime ∧ p = 2 ^ k * q + 1} := by
  unfold twoPowerConjecture
  have h : {p : ℕ | Nat.Prime p ∧ ∃ k q : ℕ, Nat.Prime q ∧ p = 2 ^ k * q + 1} =
      {p : ℕ | ∃ q k, p.Prime ∧ q.Prime ∧ p = 2 ^ k * q + 1} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, k, q, hq, he⟩; exact ⟨q, k, hp, hq, he⟩
    · rintro ⟨q, k, hp, hq, he⟩; exact ⟨hp, k, q, hq, he⟩
  rw [h]

example : twoThreePowerConjecture ↔
    Set.Infinite {p : ℕ | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} := by
  unfold twoThreePowerConjecture
  have h : {p : ℕ | Nat.Prime p ∧ ∃ k l q : ℕ, Nat.Prime q ∧ p = 2 ^ k * 3 ^ l * q + 1} =
      {p : ℕ | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, k, l, q, hq, he⟩; exact ⟨q, k, l, hp, hq, he⟩
    · rintro ⟨q, k, l, hp, hq, he⟩; exact ⟨hp, k, l, q, hq, he⟩
  rw [h]

end MappedNumberTheoryInterfaces.PrimeTwoThreePowerForms


namespace MappedNumberTheoryInterfaces.RealQuadraticClassNumberOne

open OpenConjectures.NumberTheory.RealQuadraticClassNumberOne

open Polynomial in
example (d : ℤ) : HasClassNumberOne d ↔ ∃ (h₂ : Irreducible (X ^ 2 - C (d : ℚ))),
    have := Fact.mk h₂
    NumberField.classNumber (AdjoinRoot (X ^ 2 - C (d : ℚ))) = 1 := Iff.rfl

example : conjecture ↔ { d : ℤ | Squarefree d ∧ d > 1 ∧ HasClassNumberOne d }.Infinite := Iff.rfl

end MappedNumberTheoryInterfaces.RealQuadraticClassNumberOne


namespace MappedNumberTheoryInterfaces.SelfridgeSmallestSierpinski

open OpenConjectures.NumberTheory.SelfridgeSmallestSierpinski

example (k : ℕ) : IsSierpinskiNumber k ↔
    ¬ 2 ∣ k ∧ ∀ n, (1 < k * 2 ^ n + 1 ∧ ¬ (k * 2 ^ n + 1).Prime) := Iff.rfl

example : conjecture ↔ IsLeast {k : ℕ | IsSierpinskiNumber k} 78557 := Iff.rfl

end MappedNumberTheoryInterfaces.SelfridgeSmallestSierpinski


namespace MappedNumberTheoryInterfaces.SexyPrimeConjecture

open OpenConjectures.NumberTheory.SexyPrimeConjecture

example : conjecture ↔ Infinite {p : ℕ | _root_.Prime p ∧ _root_.Prime (p + 6)} := by
  unfold conjecture
  rw [Set.infinite_coe_iff]
  simp only [Nat.prime_iff]

end MappedNumberTheoryInterfaces.SexyPrimeConjecture


namespace MappedNumberTheoryInterfaces.SquareSetSumsetPowerGrowth

open OpenConjectures.NumberTheory.SquareSetSumsetPowerGrowth

open scoped Pointwise in
example : conjecture ↔ ∃ c > (0 : ℝ), ∀ (A : Finset ℕ), (∀ a ∈ A, IsSquare a) → 2 ≤ A.card →
    ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c) := Iff.rfl

end MappedNumberTheoryInterfaces.SquareSetSumsetPowerGrowth


namespace MappedNumberTheoryInterfaces.TotientSeriesIrrationality

open OpenConjectures.NumberTheory.TotientSeriesIrrationality

open scoped Nat in
example : conjecture ↔ Irrational (∑' n : ℕ, (φ n) / (2 ^ n)) := Iff.rfl

end MappedNumberTheoryInterfaces.TotientSeriesIrrationality


#check OpenConjectures.NumberTheory.ErdosProblem1206Question1.IsSidon
#check OpenConjectures.NumberTheory.ErdosProblem1206Question1.conjecture
#check OpenConjectures.NumberTheory.ErdosProblem279.conjecture
#check OpenConjectures.NumberTheory.ErdosProblem307.conjecture
#check OpenConjectures.NumberTheory.ErdosProblem322.representationCount
#check OpenConjectures.NumberTheory.ErdosProblem322.conjecture
#check OpenConjectures.NumberTheory.ErdosProblem349ThreeHalvesParity.threeHalvesFloor
#check OpenConjectures.NumberTheory.ErdosProblem349ThreeHalvesParity.oddInfinitelyOften
#check OpenConjectures.NumberTheory.ErdosProblem349ThreeHalvesParity.evenInfinitelyOften
#check OpenConjectures.NumberTheory.ErdosProblem479.conjecture
#check OpenConjectures.NumberTheory.ErdosProblem699.conjecture
#check OpenConjectures.NumberTheory.ErdosShiftedBinarySeriesTranscendence.conjecture
#check OpenConjectures.NumberTheory.FactorialResidueAsymptotic.factorialResidues
#check OpenConjectures.NumberTheory.FactorialResidueAsymptotic.conjecture
#check OpenConjectures.NumberTheory.FermatNumbersCompositeBeyondFour.conjecture
#check OpenConjectures.NumberTheory.FiniteB3ExtremalAsymptotic.HasDistinctTripleSums
#check OpenConjectures.NumberTheory.FiniteB3ExtremalAsymptotic.f
#check OpenConjectures.NumberTheory.FiniteB3ExtremalAsymptotic.conjecture
#check OpenConjectures.NumberTheory.FourExponentialsConjecture.conjecture
#check OpenConjectures.NumberTheory.GrimmConjecture.conjecture
#check OpenConjectures.NumberTheory.InfinitelyManyFactorialPrimes.IsFactorialPrime
#check OpenConjectures.NumberTheory.InfinitelyManyFactorialPrimes.conjecture
#check OpenConjectures.NumberTheory.InfinitelyManyPerfectNumbers.conjecture
#check OpenConjectures.NumberTheory.InfinitelyManyPrimitiveWeirdNumbers.IsPrimitiveWeird
#check OpenConjectures.NumberTheory.InfinitelyManyPrimitiveWeirdNumbers.conjecture
#check OpenConjectures.NumberTheory.KummerVandiverConjecture.conjecture
#check OpenConjectures.NumberTheory.Kurepa.leftFactorial
#check OpenConjectures.NumberTheory.Kurepa.kurepaConjecture
#check OpenConjectures.NumberTheory.Kurepa.kurepaPrime
#check OpenConjectures.NumberTheory.LittlewoodConjecture.distToNearestInt
#check OpenConjectures.NumberTheory.LittlewoodConjecture.conjecture
#check OpenConjectures.NumberTheory.LogPiIrrationality.conjecture
#check OpenConjectures.NumberTheory.MahlerThreeHalvesConjecture.IsZNumber
#check OpenConjectures.NumberTheory.MahlerThreeHalvesConjecture.conjecture
#check OpenConjectures.NumberTheory.MersenneDivisorSumDoublingRatio.mersenneDivisorSum
#check OpenConjectures.NumberTheory.MersenneDivisorSumDoublingRatio.conjecture
#check OpenConjectures.NumberTheory.OddWeirdNumberExistence.conjecture
#check OpenConjectures.NumberTheory.OeisA114137EveryOddGap.conjecture
#check OpenConjectures.NumberTheory.OeisA11545GalperinInterval.conjecture
#check OpenConjectures.NumberTheory.PrimeGapMeanSquareBound.conjecture
#check OpenConjectures.NumberTheory.PrimeLcmInequality.conjecture
#check OpenConjectures.NumberTheory.PrimeTripletInfinitude.conjecture
#check OpenConjectures.NumberTheory.PrimeTwoThreePowerForms.twoPowerConjecture
#check OpenConjectures.NumberTheory.PrimeTwoThreePowerForms.twoThreePowerConjecture
#check OpenConjectures.NumberTheory.RealQuadraticClassNumberOne.HasClassNumberOne
#check OpenConjectures.NumberTheory.RealQuadraticClassNumberOne.conjecture
#check OpenConjectures.NumberTheory.RiemannZetaValues.irrational_seven
#check OpenConjectures.NumberTheory.RiemannZetaValues.irrational_nine
#check OpenConjectures.NumberTheory.RiemannZetaValues.irrational_eleven
#check OpenConjectures.NumberTheory.RiemannZetaValues.irrational_odd
#check OpenConjectures.NumberTheory.SelfridgeFermatFactorCounts.distinctPrimeFactorCount
#check OpenConjectures.NumberTheory.SelfridgeFermatFactorCounts.conjecture
#check OpenConjectures.NumberTheory.SelfridgeSmallestSierpinski.IsSierpinskiNumber
#check OpenConjectures.NumberTheory.SelfridgeSmallestSierpinski.conjecture
#check OpenConjectures.NumberTheory.SexyPrimeConjecture.conjecture
#check OpenConjectures.NumberTheory.ShiftedConsecutiveProductDivisibility.conjecture
#check OpenConjectures.NumberTheory.SquareSetSumsetPowerGrowth.conjecture
#check OpenConjectures.NumberTheory.SuranyiFactorialEquation.conjecture
#check OpenConjectures.NumberTheory.TotientSeriesIrrationality.conjecture


namespace MappedNumberTheoryInterfaces
open OpenConjectures.NumberTheory

example : Kurepa.leftFactorial 0 = 0 := by decide
example : Kurepa.leftFactorial 4 = 10 := by decide
example : MersenneDivisorSumDoublingRatio.mersenneDivisorSum 0 = 0 := by decide
example : MersenneDivisorSumDoublingRatio.mersenneDivisorSum 2 = 3 := by decide

#check_failure (show Kurepa.kurepaConjecture from Kurepa.kurepaConjecture)
#check_failure (show InfinitelyManyPrimitiveWeirdNumbers.conjecture from
  InfinitelyManyPrimitiveWeirdNumbers.conjecture)
end MappedNumberTheoryInterfaces
