/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Kloosterman moments as counts of simultaneous zero sums

Averaging over two additive frequencies imposes two equations on tuples of units.
The terms at zero frequency account for the correction to the count.

## References

* N. Elkies, Harvard Math 229, *An application of Kloosterman sums*, Exercises 1, 2 and 5,
  p. 3, <https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- **Prime-modulus Kloosterman sum.**
For a prime $p$, a complex additive character $e$ of the field $\mathbb F_p$, and
$a,b\in\mathbb F_p$, sum $e(ax+b/x)$ over the nonzero elements $x$ of the field.

Source: N. Elkies, *An application of Kloosterman sums*, (1), pp. 1–2,
<https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf>. -/
public noncomputable def primeKloosterman (e : AddChar (ZMod p) ℂ) (a b : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ, e (a * x + b * (↑x : ZMod p)⁻¹)

private lemma split0 (f : ZMod p → ℂ) : ∑ x, f x = f 0 + ∑ x : (ZMod p)ˣ, f x := by
  classical
  have hu := Equiv.sum_comp (unitsEquivNeZero (G₀ := ZMod p)) (fun x ↦ f x.val)
  have hs := Fintype.sum_subtype_add_sum_subtype (fun x : ZMod p ↦ x = 0) f
  simpa [← hu] using hs.symm

private lemma changeFirst (e : AddChar (ZMod p) ℂ) (a : (ZMod p)ˣ) (b : ZMod p) :
    primeKloosterman e a b = primeKloosterman e 1 (a * b) := by
  unfold primeKloosterman
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun x : (ZMod p)ˣ ↦ e (1 * x + (a*b) * (↑x:ZMod p)⁻¹))]
  apply sum_congr rfl; intro x _; congr 1
  change (a : ZMod p) * x + b * (↑x)⁻¹ = 1 * ((a*x : (ZMod p)ˣ) : ZMod p) + _
  simp only [one_mul, Equiv.coe_mulLeft, Units.val_mul]
  field_simp

private lemma axes (e : AddChar (ZMod p) ℂ) (he : e ≠ 1) (a : (ZMod p)ˣ) :
    primeKloosterman e a 0 = -1 ∧ primeKloosterman e 0 a = -1 := by
  have h := AddChar.sum_mulShift (a : ZMod p) (AddChar.IsPrimitive.of_ne_one he)
  rw [split0, ite_eq_right a.ne_zero] at h
  have hu : ∑ x : (ZMod p)ˣ, e ((a : ZMod p) * x) = -1 := by
    simp only [zero_mul, e.map_zero_eq_one, Nat.cast_zero] at h
    rw [add_comm] at h; simpa only [mul_comm] using (eq_neg_of_add_eq_zero_left h)
  constructor
  · simpa only [primeKloosterman,zero_mul,add_zero] using hu
  · simp only [primeKloosterman, zero_mul, zero_add]
    simpa only [Equiv.inv_apply, Units.val_inv_eq_inv_val] using
      (Equiv.sum_comp (Equiv.inv (ZMod p)ˣ) (fun u ↦ e ((a:ZMod p)*u))).trans hu

/-- **Kloosterman moments and reciprocal zero sums.**
Let $p$ be prime and $e$ a nontrivial complex additive character of $\mathbb F_p$. For a
positive integer $n$, let $C$ count ordered $n$-tuples of nonzero field elements whose sum
and whose sum of inverses are both zero. For $K(a,b)=\sum_{x\ne0}e(ax+b/x)$, the moment
$S_n=\sum_{b\ne0}K(1,b)^n$ satisfies $(p-1)S_n=p^2C-(p-1)^n-2(p-1)(-1)^n$.
The hypothesis $0<n$ follows the source; the proof does not use it.

Source: posed as an exercise in N. Elkies, *An application of Kloosterman sums*, Exercise 5, p. 3,
<https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf>. The formulation with any
nontrivial additive character is derived here by finite orthogonality. -/
public theorem kloosterman_moment_count (e : AddChar (ZMod p) ℂ) (he : e ≠ 1)
    (n : ℕ) (_hn : 0 < n) :
    let C := Fintype.card {v : Fin n → (ZMod p)ˣ //
      (∑ i, (v i : ZMod p)) = 0 ∧ (∑ i, (v i : ZMod p)⁻¹) = 0}
    ((p:ℂ)-1) * ∑ b : (ZMod p)ˣ, primeKloosterman e 1 b ^ n =
      (p:ℂ)^2*C - ((p:ℂ)-1)^n - 2*((p:ℂ)-1)*(-1)^n := by
  classical
  have sizeU : (Fintype.card (ZMod p)ˣ : ℂ) = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
      Nat.cast_sub (Fact.out : p.Prime).one_le]; simp
  let T := Fin n → (ZMod p)ˣ
  let A (v : T) := ∑ i, (v i : ZMod p)
  let B (v : T) := ∑ i, (v i : ZMod p)⁻¹
  have expand (a b : ZMod p) : primeKloosterman e a b ^ n = ∑ v : T, e (a*A v) * e (b*B v) := by
    rw [primeKloosterman,Fintype.sum_pow]; apply sum_congr rfl; intro v _
    rw [← e.map_add_eq_mul]; simp only [A,B,mul_sum,← sum_add_distrib]
    generalize (univ : Finset (Fin n)) = t
    induction t using Finset.induction_on with
    | empty => simp only [prod_empty,sum_empty,e.map_zero_eq_one]
    | insert i t hi ih => rw [prod_insert hi,sum_insert hi,ih]; simp only [e.map_add_eq_mul]
  have H : (∑ a : ZMod p, ∑ b : ZMod p, primeKloosterman e a b ^ n) =
      (p:ℂ)^2 * Fintype.card {v : T // A v = 0 ∧ B v = 0} := by
    simp_rw [expand]; apply Eq.trans (sum_congr rfl fun a _ ↦ sum_comm ..); rw [sum_comm]
    simp_rw [← mul_sum, AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one he), ← sum_mul,
      AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one he), ZMod.card]
    rw [Fintype.card_subtype, ← sum_boole, mul_sum]; apply sum_congr rfl; intro v _
    by_cases h : A v = 0 <;> by_cases h' : B v = 0 <;> simp [h,h',sq]
  have h00 : primeKloosterman e 0 0 = p-1 := by
    simpa only [primeKloosterman, zero_mul, add_zero, e.map_zero_eq_one, sum_const,
    card_univ, nsmul_eq_mul, mul_one] using sizeU
  have hdouble (a : (ZMod p)ˣ) : (∑ b : (ZMod p)ˣ, primeKloosterman e a b ^ n) =
      ∑ b : (ZMod p)ˣ, primeKloosterman e 1 b ^ n := by
    simp_rw [changeFirst]; simpa only [Equiv.coe_mulLeft,Units.val_mul] using
      Equiv.sum_comp (Equiv.mulLeft a) (fun b ↦ primeKloosterman e 1 b.val ^ n)
  rw [split0] at H
  simp_rw [split0 (fun b ↦ primeKloosterman e _ b ^ n)] at H
  simp only [h00, fun b ↦ (axes e he b).2, fun a ↦ (axes e he a).1, hdouble, sum_const,
    card_univ,nsmul_eq_mul,sizeU] at H
  dsimp only; change _ = (p:ℂ)^2 * Fintype.card {v : T // A v = 0 ∧ B v = 0} - _ - _
  linear_combination H


/-- **The first two Kloosterman moments.**
For a prime $p$, a nontrivial complex additive character $e$ of $\mathbb F_p$, and the
Kloosterman sum $K(1,b)=\sum_{x\ne0}e(x+b/x)$, summation over nonzero $b$ gives first
moment $1$ and second moment $p^2-p-1$.

Source: posed as an exercise in N. Elkies, *An application of Kloosterman sums*, Exercise 5, p. 3,
<https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf>. -/
public theorem kloosterman_first_second (e : AddChar (ZMod p) ℂ) (he : e ≠ 1) :
    (∑ b : (ZMod p)ˣ, primeKloosterman e 1 b) = 1 ∧
    (∑ b : (ZMod p)ˣ, primeKloosterman e 1 b ^ 2) = (p : ℂ)^2-p-1 := by
  classical
  let V (n : ℕ) := {v : Fin n → (ZMod p)ˣ //
    (∑ i, (v i : ZMod p)) = 0 ∧ (∑ i, (v i : ZMod p)⁻¹) = 0}
  have : IsEmpty (V 1) := ⟨fun v ↦ (v.val 0).ne_zero (by simpa using v.prop.1)⟩
  let E : V 2 ≃ (ZMod p)ˣ :=
    { toFun := fun v ↦ v.val 0
      invFun := fun u ↦ ⟨![u,-u], by
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        change (u : ZMod p) + (-u : (ZMod p)ˣ).val = 0 ∧ (u.val)⁻¹ + (-u : (ZMod p)ˣ).val⁻¹ = 0
        simp only [Units.val_neg, inv_neg, add_neg_cancel, and_self]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; funext i; fin_cases i
        · rfl
        · apply Units.ext; change -(v.val 0 : ZMod p) = (v.val 1 : ZMod p)
          have h := v.prop.1; rw [Fin.sum_univ_two] at h; exact (neg_eq_of_add_eq_zero_right h)
      right_inv := fun _ ↦ rfl }
  have p1 : (p : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  have h₁ := kloosterman_moment_count e he 1 (by decide)
  have h₂ := kloosterman_moment_count e he 2 (by decide)
  change _ = (p:ℂ)^2 * Fintype.card (V 1) - _ - _ at h₁
  change _ = (p:ℂ)^2 * Fintype.card (V 2) - _ - _ at h₂
  rw [Fintype.card_of_isEmpty] at h₁
  rw [Fintype.card_congr E,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out,
    Nat.cast_sub (Fact.out : p.Prime).one_le] at h₂
  simp only [pow_one,Nat.cast_zero,mul_zero,Nat.cast_one] at h₁ h₂
  constructor
  · apply mul_left_cancel₀ p1; linear_combination h₁
  · apply mul_left_cancel₀ p1; linear_combination h₂

end MathlibExt.NumberTheory
