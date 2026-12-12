/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ArithmeticCheckability
public import CSLibExt.Logics.Propositional.CookReckhowProperties

/-! Tests for the arithmetic checkability definitions: a polynomial family of degree one, its
values at bitstrings and as an oracle (on an encoded list of integers and on a bitstring that
decodes to no list), and an extension under projection of the first-bit oracle, together with a
family that fails to extend it. Then the page's classes: polynomial-time computable families, the
languages that accept or reject every bitstring in ALG-PF and ALG-PF∗ and in their versions
relative to a family oracle, which checks the length and clause bookkeeping of each definition,
and a self-algebrizing oracle. -/

namespace Cslib.Complexity.ArithmeticCheckability

open MvPolynomial MetaMathlibExt.BitstringEncoding
open MetaMathlibExt (BitstringEncoding)
open Cslib.Complexity.Classes (IsPolyTimeWithOracle evalOracle)

/-- The sums $f_n = y_1 + \dots + y_n$. -/
private noncomputable def sumFamily (n : ℕ) : MvPolynomial (Fin n) ℤ := ∑ i, X i

/-- The sums have total degree at most one, so they form a polynomial family. -/
example : IsPolynomialFamily sumFamily := by
  refine ⟨1, fun n => ?_⟩
  simp only [Polynomial.eval_one, sumFamily]
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_X i).le

/-- At a bitstring, the sum counts the true bits. -/
example : evalBits sumFamily [true, false, true] = 2 := by
  simp [evalBits, sumFamily, Fin.sum_univ_three]

/-- As an oracle, the family answers the encoded point $(2, -5)$ with $2 + (-5) = -3$. -/
example : familyOracle sumFamily (bitEncode [(2 : ℤ), -5]) = -3 := by
  simp [familyOracle, sumFamily, Fin.sum_univ_two]

/-- The bitstring `[true]` encodes no list of integers, so the oracle answers it with `0`. -/
example : familyOracle sumFamily [true] = 0 := by
  have h : bitDecode (α := List ℤ) [true] = none := rfl
  simp [familyOracle, h]

/-- The first-bit oracle: true exactly on the bitstrings that start with true. -/
private def firstBit (x : List Bool) : Bool := x.headD false

/-- The polynomials $\tilde A_n = y_2$ for $n \ge 2$ and $\tilde A_0 = \tilde A_1 = 0$. -/
private noncomputable def secondVariable (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  if h : 2 ≤ n then X ⟨1, h⟩ else 0

/-- They extend the first-bit oracle under projection: $\tilde A_{n+1}(0, x_1, \dots, x_n)$ is
$x_1$ for $n \ge 1$ and $0$ for $n = 0$. -/
example : ExtendsUnderProjection secondVariable firstBit := by
  intro x
  cases x with
  | nil => simp [evalBits, secondVariable, firstBit]
  | cons b t => cases b <;> simp [evalBits, secondVariable, firstBit]

/-- They have total degree at most one. -/
example : IsPolynomialFamily secondVariable := by
  refine ⟨1, fun n => ?_⟩
  unfold secondVariable
  split_ifs <;> simp [totalDegree_X]

/-- The zero family does not extend the first-bit oracle under projection: at `x = [true]` it
gives $0$ where the oracle gives $1$. -/
example : ¬ ExtendsUnderProjection (fun n => (0 : MvPolynomial (Fin n) ℤ)) firstBit := by
  intro h
  simpa [evalBits, firstBit] using h [true]

/-! ### Polynomial-time families and the classes ALG-PF and ALG-PF∗ -/

/-- A constant map is computable in polynomial time with any oracle, by a machine that makes no
query: with zero rounds it outputs `final` on the empty history. -/
private theorem isPolyTimeWithOracle_const {α β γ : Type} [BitstringEncoding α]
    [BitstringEncoding β] [BitstringEncoding γ] (O : List Bool → γ) (b : β) :
    IsPolyTimeWithOracle O (fun _ : α => b) :=
  ⟨0, 0, fun _ => [], fun _ => b, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, fun _ => by simp [evalOracle]⟩

/-- The constant family $f_n = 1$ is polynomial-time computable. -/
example : IsPolyTimeFamily (fun n => (1 : MvPolynomial (Fin n) ℤ)) :=
  ⟨fun _ => 1, Cslib.Complexity.isPolyTime_const _, fun _ _ => by simp⟩

/-- It is also polynomial-time computable with the family oracle of the sums. -/
example : IsPolyTimeFamilyWithOracle (familyOracle sumFamily)
    (fun n => (1 : MvPolynomial (Fin n) ℤ)) :=
  ⟨fun _ => 1, isPolyTimeWithOracle_const _ _, fun _ _ => by simp⟩

/-- ALG-PF contains the language that accepts every bitstring: with $f_n = 1$ and $m = 0$, the
empty witness gives $f_n(x) = 1 \ne 0$. -/
example : (fun _ : List Bool => true) ∈ ALGPF := by
  refine ⟨fun _ => 1, fun _ => 0, ⟨0, fun n => by simp⟩,
    ⟨fun _ => 1, Cslib.Complexity.isPolyTime_const _, fun n y => by simp⟩,
    ⟨0, fun n => by simp⟩, Cslib.Complexity.isPolyTime_const _, fun x => ?_⟩
  simp [evalBits]

/-- ALG-PF∗ contains the language that accepts every bitstring: $f_n = 1$, $m = 0$ and the empty
proof, so the last clause, about proofs other than the empty one, holds vacuously. -/
example : (fun _ : List Bool => true) ∈ ALGPFStar := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => [], ⟨0, fun n => by simp⟩,
    ⟨fun _ => 1, Cslib.Complexity.isPolyTime_const _, fun n y => by simp⟩,
    ⟨0, fun n => by simp⟩, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, fun x => by simp, fun x => ?_⟩
  refine ⟨fun _ => by simp [evalBits], fun h => by simp at h, fun y hy hne => ?_⟩
  simp at hy
  exact absurd hy hne

/-- ALG-PF∗ contains the language that rejects every bitstring, through $f_n = 0$. -/
example : (fun _ : List Bool => false) ∈ ALGPFStar := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => [], ⟨0, fun n => by simp⟩,
    ⟨fun _ => 0, Cslib.Complexity.isPolyTime_const _, fun n y => by simp⟩,
    ⟨0, fun n => by simp⟩, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, fun _ => rfl, fun x => ?_⟩
  simp [evalBits]

/-- Relative to the family oracle of any family, ALG-PF contains the language that accepts every
bitstring. -/
example (f : (n : ℕ) → MvPolynomial (Fin n) ℤ) :
    (fun _ : List Bool => true) ∈ ALGPFWithOracle (familyOracle f) := by
  refine ⟨fun _ => 1, fun _ => 0, ⟨0, fun n => by simp⟩,
    ⟨fun _ => 1, isPolyTimeWithOracle_const _ _, fun n y => by simp⟩,
    ⟨0, fun n => by simp⟩, isPolyTimeWithOracle_const _ _, fun x => ?_⟩
  simp [evalBits]

/-- Relative to the family oracle of any family, ALG-PF∗ contains the language that accepts every
bitstring. -/
example (f : (n : ℕ) → MvPolynomial (Fin n) ℤ) :
    (fun _ : List Bool => true) ∈ ALGPFStarWithOracle (familyOracle f) := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => [], ⟨0, fun n => by simp⟩,
    ⟨fun _ => 1, isPolyTimeWithOracle_const _ _, fun n y => by simp⟩,
    ⟨0, fun n => by simp⟩, isPolyTimeWithOracle_const _ _, isPolyTimeWithOracle_const _ _,
    fun _ => rfl, fun x => ?_⟩
  refine ⟨fun _ => by simp [evalBits], fun h => by simp at h, fun y hy hne => ?_⟩
  exact absurd (List.eq_nil_of_length_eq_zero hy) hne

/-- The oracle that rejects every bitstring is self-algebrizing, through the zero family. -/
example : IsSelfAlgebrizing (fun _ => false) :=
  ⟨fun _ => 0, ⟨0, fun n => by simp⟩,
    ⟨fun _ => 0, isPolyTimeWithOracle_const _ _, fun n y => by simp⟩,
    fun x => by simp [evalBits]⟩

end Cslib.Complexity.ArithmeticCheckability
