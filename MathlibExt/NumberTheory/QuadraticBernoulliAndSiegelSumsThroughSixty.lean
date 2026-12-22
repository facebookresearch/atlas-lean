/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Two quadratic Bernoulli sums at positive fundamental discriminants -/

namespace MetaMathlibExt
open Finset
private def fundamental (d : ℕ) :=
  (d % 4 = 1 ∧ Squarefree d) ∨
    (d % 4 = 0 ∧ (d / 4 % 4 = 2 ∨ d / 4 % 4 = 3) ∧ Squarefree (d / 4))

private instance decFund (d : ℕ) : Decidable (fundamental d) := by
  unfold fundamental
  infer_instance

private def localSign (d p : ℕ) : ℤ :=
  if d % p = 0 then 0
  else
    if p = 2 then (if d % 8 = 1 ∨ d % 8 = 7 then 1 else -1)
    else if ∃ a ∈ range p, a * a % p = d % p then 1 else -1

private def ch (d a : ℕ) : ℤ :=
  (a.primeFactorsList.map (localSign d)).prod

private def pol (j : ℕ) (x : ℚ) :=
  if j = 2 then x ^ 2 - x + 1 / 6 else x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30

private def bern (d j : ℕ) : ℚ :=
  (d : ℚ) ^ (j - 1) * ∑ a ∈ Icc 1 d, (ch d a : ℚ) * pol j (a / d)

private def sig (j n : ℕ) : ℤ :=
  ∑ t ∈ n.divisors, (t : ℤ) ^ j

private def siegel (d j scale : ℕ) : ℤ :=
  ∑ s ∈ range (d.sqrt + 1),
    if s ^ 2 < d ∧ scale ∣ d - s ^ 2 then
      (if s = 0 then 1 else 2) * sig j ((d - s ^ 2) / scale)
    else 0

private def ds : Fin 18 → ℕ :=
  ![5, 8, 12, 13, 17, 21, 24, 28, 29, 33, 37, 40, 41, 44, 53, 56, 57, 60]

private def a2 : Fin 18 → ℚ :=
  ![4 / 5, 2, 4, 4, 8, 8, 12, 16, 12, 24, 20, 28, 32, 28, 28, 40, 56, 48]

private def a4 : Fin 18 → ℚ :=
  ![-8, -44, -184, -232, -656, -1232, -2088, -3616, -3768, -6768, -9032, -12616, -14336,
    -17224, -31000, -40048, -45872, -51552]

private theorem discr : (Icc 2 60).filter fundamental = univ.image ds := by decide +kernel

private theorem values : ∀ i : Fin 18, bern (ds i) 2 = a2 i ∧ bern (ds i) 4 = a4 i := by
  decide +kernel

private theorem sums :
    ∀ i : Fin 18,
      let d := ds i
      (2 : ℚ) * siegel d 1 4 / 5 = a2 i ∧
        (-4 : ℚ) * siegel d 3 4 = a4 i ∧
          siegel d 1 1 = (9 - 2 * ch d 2) * siegel d 1 4 ∧
            siegel d 3 1 = (129 - 8 * ch d 2) * siegel d 3 4 :=
  by decide +kernel

/-- **Quadratic Bernoulli values and Siegel sums through discriminant 60**

For a positive fundamental discriminant $1<D\le60$, let $\chi(a)=(D/a)$ and
$B_{j,\chi}=D^{j-1}\sum_{a=1}^D\chi(a) B_j(a/D)$, with $B_2(x)=x^2-x+1/6$ and
$B_4(x)=x^4-2x^3+x^2-1/30$. Define $S_j(t)=\sum_{s^2<D,\,t\mid D-s^2}\sigma_j((D-s^2)/t)$
for integer $s$. Then $B_{2,\chi}=2S_1(4)/5$, $B_{4,\chi}=-4S_3(4)$,
$S_1(1)=(9-2\chi(2))S_1(4)$ and $S_3(1)=(129-8\chi(2))S_3(4)$. Of the 18 discriminants
in this range, only $D=5$ gives a nonintegral second value, $4/5$. At $D=60$ the two
Bernoulli values are $48$ and $-51552$. The Kronecker symbol is computed prime by prime:
it is zero at a common factor, detects squares at odd primes, and at 2 is positive on
$D\equiv1,7\pmod8$ and negative on $D\equiv3,5\pmod8$.

Source: Henri Cohen, [An Introduction to Modular Forms](https://arxiv.org/pdf/1809.10907#page=56),
§7.2, Proposition 7.5, p. 56. The finite sums are compared directly, without assuming a
special-value formula for a zeta function. -/
public theorem quadratic_bernoulli_and_siegel_sums_through_sixty :
    let f (d : ℕ) :=
      d % 4 = 1 ∧ Squarefree d ∨
        d % 4 = 0 ∧ (d / 4 % 4 = 2 ∨ d / 4 % 4 = 3) ∧ Squarefree (d / 4)
    let chi (d a : ℕ) : ℤ :=
      (a.primeFactorsList.map fun p ↦
          if d % p = 0 then 0
          else
            if p = 2 then (if d % 8 = 1 ∨ d % 8 = 7 then 1 else -1)
            else if ∃ x ∈ range p, x * x % p = d % p then 1 else -1).prod
    let B (d j : ℕ) : ℚ :=
      (d : ℚ) ^ (j - 1) *
        ∑ a ∈ Icc 1 d,
          (chi d a : ℚ) *
            (let x : ℚ := a / d;
            if j = 2 then x ^ 2 - x + 1 / 6 else x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30)
    let S (d j t : ℕ) : ℤ :=
      ∑ s ∈ range (d.sqrt + 1),
        if s ^ 2 < d ∧ t ∣ d - s ^ 2 then
          (if s = 0 then 1 else 2) * (∑ v ∈ ((d - s ^ 2) / t).divisors, (v : ℤ) ^ j)
        else 0
    let D : Fin 18 → ℕ :=
      ![5, 8, 12, 13, 17, 21, 24, 28, 29, 33, 37, 40, 41, 44, 53, 56, 57, 60]
    (∀ d : ℕ, 2 ≤ d ∧ d ≤ 60 ∧ f d ↔ ∃ i, D i = d) ∧
      (∀ i : Fin 18,
          B (D i) 2 =
              ![4 / 5, 2, 4, 4, 8, 8, 12, 16, 12, 24, 20, 28, 32, 28, 28, 40, 56, 48] i ∧
            B (D i) 4 =
              ![-8, -44, -184, -232, -656, -1232, -2088, -3616, -3768, -6768, -9032, -12616,
                  -14336, -17224, -31000, -40048, -45872, -51552]
                i) ∧
        ∀ i : Fin 18,
          let d := D i;
          B d 2 = 2 * S d 1 4 / 5 ∧
            B d 4 = -4 * S d 3 4 ∧
              S d 1 1 = (9 - 2 * chi d 2) * S d 1 4 ∧
                S d 3 1 = (129 - 8 * chi d 2) * S d 3 4 ∧ ((B d 2).den = 1 ↔ d ≠ 5) := by
  intro f ch B S D
  refine ⟨?_, values, ?_⟩
  · intro d; change (2 ≤ d ∧ d ≤ 60 ∧ fundamental d ↔ ∃ i : Fin 18, ds i = d);
    have h := Finset.ext_iff.mp discr d;
    simpa only [mem_filter, mem_Icc, mem_image, mem_univ, true_and, and_assoc] using h
  · intro i; have e := values i; have h := sums i
    exact
      ⟨e.1.trans h.1.symm, e.2.trans h.2.1.symm, h.2.2.1, h.2.2.2, by
        change (bern (ds i) 2).den = 1 ↔ ds i ≠ 5; rw [e.1];
        exact (by decide +kernel : ∀ j : Fin 18, (a2 j).den = 1 ↔ ds j ≠ 5) i⟩

end MetaMathlibExt
