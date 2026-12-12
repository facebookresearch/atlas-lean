/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.HomogeneousDepthFour
import Mathlib.Tactic.NormNum

/-! # Tests for bounded-fan-in depth-four circuits -/

namespace CSLibExtTest.Complexity.Algebraic

open Cslib.Complexity.Algebraic
open scoped BigOperators

noncomputable section

/-- The two summands are `(1 + 2X)(1 + X)` and the empty product. -/
private def affineExample : DepthFourCircuit Unit ℕ where
  summandCount := 2
  factorCount i := if i.val = 0 then 2 else 0
  monomialCount _ _ := 2
  exponents _ _ k := if k.val = 0 then 0 else Finsupp.single () 1
  coefficient _ j k := if j.val = 0 ∧ k.val = 1 then 2 else 1

/-- Both sum layers, the upper product layer and the empty product contribute
   to the result. -/
example : MvPolynomial.eval (fun _ => 3) affineExample.polynomial = 29 := by
  rw [DepthFourCircuit.eval_polynomial]
  change (∑ i : Fin 2, ∏ j : Fin (if i.val = 0 then 2 else 0),
    ∑ k : Fin 2, (if j.val = 0 ∧ k.val = 1 then 2 else 1) *
      (if k.val = 0 then (0 : Unit →₀ ℕ) else Finsupp.single () 1).prod
        (fun _ n => (3 : ℕ) ^ n)) = 29
  norm_num [Fin.sum_univ_two, Finsupp.prod_single_index]
  change (∏ j : Fin 2, (1 + if j.val = 0 then 6 else 3)) = 28
  norm_num [Fin.prod_univ_two]

example : affineExample.HasProductFanIn 2 1 := by
  constructor
  · intro i
    by_cases hi : i.val = 0 <;> simp [affineExample, hi]
  · intro _ _ k
    by_cases hk : k.val = 0 <;> simp [affineExample, hk, Finsupp.degree_single]

/-- The two factors at the first summand rule out upper fan-in one. -/
example : ¬ affineExample.HasProductFanIn 1 1 := by
  intro h
  have h0 : 2 ≤ 1 := h.1 (0 : Fin 2)
  exact (by decide : ¬ (2 : ℕ) ≤ 1) h0

/-- The size counts both upper products, both factor sums and all four monomial gates. -/
example : affineExample.size = 9 := by
  change (1 + ∑ i : Fin 2, (1 + ∑ _ : Fin (if i.val = 0 then 2 else 0), 3)) = 9
  norm_num [Fin.sum_univ_two]

/-- The first summand uses two product factors, even though the other is empty. -/
example : affineExample.depthThreeFormalDegree = 2 := by
  apply le_antisymm
  · rw [DepthFourCircuit.depthThreeFormalDegree_le_iff]
    intro i
    by_cases hi : i.val = 0 <;> simp [affineExample, hi]
  · have h : ¬ affineExample.depthThreeFormalDegree ≤ 1 := by
      intro h
      have h0 : 2 ≤ 1 := (DepthFourCircuit.depthThreeFormalDegree_le_iff _ _).1 h (0 : Fin 2)
      exact (by decide : ¬ (2 : ℕ) ≤ 1) h0
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge h)

/-- A single bottom gate with exponent two violates bottom fan-in one even
   when its coefficient is zero. -/
private def zeroSquareGate : DepthFourCircuit Unit ℕ where
  summandCount := 1
  factorCount _ := 1
  monomialCount _ _ := 1
  exponents _ _ _ := Finsupp.single () 2
  coefficient _ _ _ := 0

example : ¬ zeroSquareGate.HasProductFanIn 1 1 := by
  intro h
  have h0 : (Finsupp.single () 2 : Unit →₀ ℕ).degree ≤ 1 :=
    h.2 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)
  norm_num [Finsupp.degree_single] at h0

/-- Multiplying two homogeneous factors of degree one gives a circuit of degree two. -/
example : (let square : DepthFourCircuit Unit ℕ :=
      { summandCount := 1
        factorCount := fun _ => 2
        monomialCount := fun _ _ => 1
        exponents := fun _ _ _ => Finsupp.single () 1
        coefficient := fun _ _ _ => 1 }
    square.polynomial.IsHomogeneous 2) := by
  intro square
  apply DepthFourCircuit.isHomogeneous_polynomial
  intro i
  refine ⟨fun _ => 1, ?_, fun j => ?_⟩
  · simp [square]
  · simpa [DepthFourCircuit.factorPolynomial, square] using
      (MvPolynomial.isHomogeneous_monomial (σ := Unit) (1 : ℕ)
        (d := Finsupp.single () 1) (n := 1) (by simp))

/-- The zero gate above is a zero factor, so it may be assigned any degree, here one,
   even though its listed monomial has degree two. -/
example : zeroSquareGate.IsHomogeneousAt 1 := by
  intro _
  refine ⟨fun _ => 1, by show (∑ _j : Fin 1, (1 : ℕ)) = 1; simp, fun _ => ?_⟩
  simp [zeroSquareGate, DepthFourCircuit.factorPolynomial, MvPolynomial.isHomogeneous_zero]

/-- The product `X² · 0`, whose second factor is zero because its only coefficient is. -/
private def squareTimesZero : DepthFourCircuit Unit ℕ where
  summandCount := 1
  factorCount _ := 2
  monomialCount _ _ := 1
  exponents _ _ _ := Finsupp.single () 2
  coefficient _ j _ := if j.val = 0 then 1 else 0

/-- A zero factor does not absorb the degree of a nonzero factor of its summand: `X² · 0`
   is not homogeneous at degree one, although its polynomial is zero. -/
example : ¬ squareTimesZero.IsHomogeneousAt 1 := by
  intro h
  obtain ⟨degree, hsum, hdeg⟩ := h (0 : Fin 1)
  have hX : squareTimesZero.factorPolynomial (0 : Fin 1) (0 : Fin 2) =
      MvPolynomial.monomial (Finsupp.single () 2) 1 := by
    change (∑ _k : Fin 1, MvPolynomial.monomial (Finsupp.single () 2)
      (if (0 : Fin 2).val = 0 then (1 : ℕ) else 0)) = _
    simp
  have h2 : (MvPolynomial.monomial (Finsupp.single () 2) (1 : ℕ)).IsHomogeneous 2 :=
    MvPolynomial.isHomogeneous_monomial _ (by simp [Finsupp.degree_single])
  have h0 : degree (0 : Fin 2) = 2 :=
    (hX ▸ hdeg (0 : Fin 2)).inj_right h2 (by simp)
  have hle : degree (0 : Fin 2) ≤ ∑ j, degree j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  omega

/-- The size counts one output gate, one upper product, two factor sums and two
   monomial gates. -/
example : squareTimesZero.size = 6 := by
  decide

/-- Two gates `X` in one factor: each bottom product has fan-in one, although the factor
   lists two variable occurrences in total. -/
private def twoLinearGates : DepthFourCircuit Unit ℕ where
  summandCount := 1
  factorCount _ := 1
  monomialCount _ _ := 2
  exponents _ _ _ := Finsupp.single () 1
  coefficient _ _ _ := 1

example : twoLinearGates.HasProductFanIn 1 1 := by
  refine ⟨fun _ => ?_, fun _ _ _ => ?_⟩ <;> simp [twoLinearGates, Finsupp.degree_single]

/-- The gates `X` and `X²` in one factor: the second violates bottom fan-in one, although
   the first satisfies it. -/
private def linearAndSquareGates : DepthFourCircuit Unit ℕ where
  summandCount := 1
  factorCount _ := 1
  monomialCount _ _ := 2
  exponents _ _ k := Finsupp.single () (k.val + 1)
  coefficient _ _ _ := 1

example : ¬ linearAndSquareGates.HasProductFanIn 1 1 := by
  intro h
  have h1 := h.2 (0 : Fin 1) (0 : Fin 1) (1 : Fin 2)
  simp [linearAndSquareGates, Finsupp.degree_single] at h1

end

end CSLibExtTest.Complexity.Algebraic
