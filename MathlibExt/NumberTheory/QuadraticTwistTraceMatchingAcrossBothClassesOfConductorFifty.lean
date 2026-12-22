/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Quadratic twist trace matching across both classes of conductor fifty -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def models : Fin 8 → ℤ × ℤ × ℤ :=
  ![(0, -1, -2), (0, -126, -552), (0, -76, 298), (0, 549, -2202), (1, -3, 1), (1, 22, -9),
    (1, -13, -219), (1, -3138, -68969)]

private def c4 (e : ℤ × ℤ × ℤ) : ℤ :=
  (1 + 4 * e.1) ^ 2 - 24 * (1 + 2 * e.2.1)

private def c6 (e : ℤ × ℤ × ℤ) : ℤ :=
  -(1 + 4 * e.1) ^ 3 + 36 * (1 + 4 * e.1) * (1 + 2 * e.2.1) - 216 * (1 + 4 * e.2.2)

private def primes : Fin 23 → ℕ :=
  ![3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def traceA : Fin 23 → ℤ :=
  ![1, 2, -3, -4, -3, 5, 6, 0, 2, 2, -3, -4, 12, 6, 0, 2, -13, 12, 11, -10, -9, 15, 2]

private def traceB : Fin 23 → ℤ :=
  ![-1, -2, -3, 4, 3, 5, -6, 0, 2, -2, -3, 4, -12, -6, 0, 2, 13, 12, -11, -10, 9, 15, -2]

private def rhs (e : ℤ × ℤ × ℤ) (x : ℤ) : ℤ :=
  x ^ 3 + e.1 * x ^ 2 + e.2.1 * x + e.2.2

private def aff (e : ℤ × ℤ × ℤ) (p : ℕ) : ℕ :=
  ((List.range p).map
      (fun x ↦
        (List.range p).countP
          (fun y ↦ ((y : ℤ) ^ 2 + x * y + y - rhs e x) % (p : ℤ) == 0))).sum

private def trace (e : ℤ × ℤ × ℤ) (p : ℕ) : ℤ :=
  (p : ℤ) - aff e p

private def chi (p : ℕ) : ℤ :=
  if ((List.range p).any (fun u ↦ u ^ 2 % p == 5 % p)) then 1 else -1

private def idxA (i : Fin 4) : Fin 8 :=
  i.castLE (by decide)

private def idxB (i : Fin 4) : Fin 8 :=
  ⟨i.val + 4, by omega⟩

private def mate : Fin 4 → Fin 4 :=
  ![2, 3, 0, 1]

private theorem matching :
    (∀ i j : Fin 4,
        let a := models (idxA i);
        let b := models (idxB j);
        c4 a ^ 3 * c6 b ^ 2 = c4 b ^ 3 * c6 a ^ 2 ↔ j = mate i) ∧
      (∀ i : Fin 4,
        let a := models (idxA i);
        let b := models (idxB (mate i));
        if i.val < 2 then c4 b = 25 * c4 a ∧ c6 b = 125 * c6 a
        else c4 a = 25 * c4 b ∧ c6 a = 125 * c6 b) :=
  by decide +kernel

private theorem localSigns :
    (∀ p : Fin 100, 3 ≤ p.val → (p.val.Prime ∧ p.val ≠ 5 ↔ ∃ j : Fin 23, primes j = p.val)) ∧
      (∀ j : Fin 23, traceB j = chi (primes j) * traceA j) ∧
        (∀ j : Fin 23, traceA j = 0 ↔ primes j = 29 ∨ primes j = 59) :=
  by decide +kernel

private theorem trace0 : ∀ j : Fin 23, trace (models 0) (primes j) = traceA j := by
  decide +kernel

private theorem trace1 : ∀ j : Fin 23, trace (models 1) (primes j) = traceA j := by
  decide +kernel

private theorem trace2 : ∀ j : Fin 23, trace (models 2) (primes j) = traceA j := by
  decide +kernel

private theorem trace3 : ∀ j : Fin 23, trace (models 3) (primes j) = traceA j := by
  decide +kernel

private theorem trace4 : ∀ j : Fin 23, trace (models 4) (primes j) = traceB j := by
  decide +kernel

private theorem trace5 : ∀ j : Fin 23, trace (models 5) (primes j) = traceB j := by
  decide +kernel

private theorem trace6 : ∀ j : Fin 23, trace (models 6) (primes j) = traceB j := by
  decide +kernel

private theorem trace7 : ∀ j : Fin 23, trace (models 7) (primes j) = traceB j := by
  decide +kernel

private theorem enumerated :
    (∀ i : Fin 8,
      ∀ j : Fin 23, trace (models i) (primes j) = if i.val < 4 then traceA j else traceB j) := by
  intro i; fin_cases i
  · exact trace0
  · exact trace1
  · exact trace2
  · exact trace3
  · exact trace4
  · exact trace5
  · exact trace6
  · exact trace7

/-- **Quadratic twist trace matching across both classes of conductor fifty**

For the four curves $y^2+xy+y=x^3+ux+v$ take $(u,v)=(-1,-2),(-126,-552),$
$(-76,298),(549,-2202)$ in that order. For $y^2+xy+y=x^3+x^2+ux+v$ take
$(-3,1),(22,-9),(-13,-219),(-3138,-68969)$. Among the sixteen comparisons between
the two families, equal $j$ occurs just for $1\mapsto3$, $2\mapsto4$, $3\mapsto1$,
$4\mapsto2$. In those four matches the second curve has $c_4,c_6$ multiplied by
$25,125$ in the first two cases and by their reciprocals in the other two.
For each prime $3\le p<100$, $p\ne5$, put $a_p=p+1-\#E(\mathbb F_p)$. All four
curves in either family have the same trace there. The second family's trace is
$(5/p)$ times the first family's. Both vanish exactly at $29,59$ in this range.
At $67$ the two traces are $-13,13$; at $89$ both are $15$.

Source: J. E. Cremona, [Algorithms for Modular Elliptic Curves](https://johncremona.github.io/book/fulltext/chapter3.pdf#page=41),
second edition, §3.9, pp. 102–103; Table 1, 50A1–50B4, p. 113; Table 3, p. 265.
The invariant matching and point counts are derived here. -/
public theorem quadratic_twist_trace_matching_across_both_classes_of_conductor_fifty :
    let models : Fin 8 → ℤ × ℤ × ℤ :=
      ![(0, -1, -2), (0, -126, -552), (0, -76, 298), (0, 549, -2202), (1, -3, 1), (1, 22, -9),
        (1, -13, -219), (1, -3138, -68969)]
    let c4 (e : ℤ × ℤ × ℤ) : ℤ := (1 + 4 * e.1) ^ 2 - 24 * (1 + 2 * e.2.1)
    let c6 (e : ℤ × ℤ × ℤ) : ℤ :=
      -(1 + 4 * e.1) ^ 3 + 36 * (1 + 4 * e.1) * (1 + 2 * e.2.1) - 216 * (1 + 4 * e.2.2)
    let primes : Fin 23 → ℕ :=
      ![3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97]
    let traceA : Fin 23 → ℤ :=
      ![1, 2, -3, -4, -3, 5, 6, 0, 2, 2, -3, -4, 12, 6, 0, 2, -13, 12, 11, -10, -9, 15, 2]
    let traceB : Fin 23 → ℤ :=
      ![-1, -2, -3, 4, 3, 5, -6, 0, 2, -2, -3, 4, -12, -6, 0, 2, 13, 12, -11, -10, 9, 15, -2]
    let rhs (e : ℤ × ℤ × ℤ) (x : ℤ) : ℤ := x ^ 3 + e.1 * x ^ 2 + e.2.1 * x + e.2.2
    let aff (e : ℤ × ℤ × ℤ) (p : ℕ) : ℕ :=
      ((List.range p).map
          (fun x ↦
            (List.range p).countP
              (fun y ↦ ((y : ℤ) ^ 2 + x * y + y - rhs e x) % (p : ℤ) == 0))).sum
    let trace (e : ℤ × ℤ × ℤ) (p : ℕ) : ℤ := (p : ℤ) - aff e p
    let chi (p : ℕ) : ℤ := if ((List.range p).any (fun u ↦ u ^ 2 % p == 5 % p)) then 1 else -1
    let idxA (i : Fin 4) : Fin 8 := i.castLE (by decide)
    let idxB (i : Fin 4) : Fin 8 := ⟨i.val + 4, by omega⟩
    let mate : Fin 4 → Fin 4 := ![2, 3, 0, 1]
    (∀ i j : Fin 4,
        let a := models (idxA i);
        let b := models (idxB j);
        c4 a ^ 3 * c6 b ^ 2 = c4 b ^ 3 * c6 a ^ 2 ↔ j = mate i) ∧
      (∀ i : Fin 4,
          let a := models (idxA i);
          let b := models (idxB (mate i));
          if i.val < 2 then c4 b = 25 * c4 a ∧ c6 b = 125 * c6 a
          else c4 a = 25 * c4 b ∧ c6 a = 125 * c6 b) ∧
        (∀ i : Fin 8,
            ∀ j : Fin 23,
              trace (models i) (primes j) = if i.val < 4 then traceA j else traceB j) ∧
          (∀ p : Fin 100,
              3 ≤ p.val → (p.val.Prime ∧ p.val ≠ 5 ↔ ∃ j : Fin 23, primes j = p.val)) ∧
            (∀ j : Fin 23, traceB j = chi (primes j) * traceA j) ∧
              (∀ j : Fin 23, traceA j = 0 ↔ primes j = 29 ∨ primes j = 59) := by
  intro models c4 c6 primes traceA traceB rhs aff trace chi idxA idxB mate
  exact ⟨matching.1, matching.2, enumerated, localSigns⟩

end MetaMathlibExt
