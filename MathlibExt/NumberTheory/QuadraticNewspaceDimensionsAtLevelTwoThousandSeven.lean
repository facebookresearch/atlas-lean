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
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Quadratic newspace dimensions at level two thousand seven -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def roots (m : ℕ) (a : ℕ) : Finset ℕ :=
  (range m).filter fun x ↦ (x ^ 2 + a * x + 1) % m = 0

private def leg (p a : ℕ) : ℤ :=
  if a % p = 0 then 0 else if (List.range p).any (fun x ↦ x ^ 2 % p = a % p) then 1 else -1

private def chi (a : ℕ) : ℤ :=
  leg 3 a * leg 223 a

private def psi (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, ((p + 1) * p ^ (m.primeFactorsList.count p - 1))

private def lam (p r c : ℕ) : ℕ :=
  if 2 * c ≤ r then
    (if r % 2 = 0 then p ^ (r / 2) + p ^ (r / 2 - 1) else 2 * p ^ ((r - 1) / 2))
  else 2 * p ^ (r - c)

private def wt (k : ℕ) : ℤ :=
  if k % 3 = 0 then 1 else if k % 3 = 1 then 0 else -1

private def lo (k : ℕ) : ℤ :=
  (896 * ((k : ℤ) - 1) - 24 + 8 * wt k) / 12

private def hi (k : ℕ) : ℤ :=
  224 * ((k : ℤ) - 1) - 4

private def window : Finset ℕ :=
  (Icc 2 48).filter fun k ↦ k % 2 = 0

private def nd (k : ℕ) : ℤ :=
  hi k - 2 * lo k

private theorem facts :
    roots 669 1 = { 262, 406 } ∧
      roots 2007 1 = ∅ ∧
        roots 669 0 = ∅ ∧
          roots 2007 0 = ∅ ∧
            chi 262 = 1 ∧
              chi 406 = 1 ∧
                chi 668 = 1 ∧
                  (∀ d ∈ (669 : ℕ).divisors,
                      (∀ a ∈ range 669, a.Coprime 669 → a % d = 1 % d → chi a = 1) ↔
                        d = 669) ∧
                    ((2007 : ℕ).divisors.filter (fun m ↦ 669 ∣ m)) = { 669, 2007 } ∧
                      psi 669 = 896 ∧
                        psi 2007 = 2688 ∧
                          lam 3 1 1 * lam 223 1 1 = 4 ∧ lam 3 2 1 * lam 223 1 1 = 8 :=
  by decide +kernel

private theorem checks :
    (∀ k ∈ window, k + 6 ∈ window → nd (k + 6) = nd k + 448) ∧
      (∀ i : Fin 4, nd (![2, 4, 6, 48] i) = (![76, 224, 372, 3508] i : ℤ)) ∧
        (∑ k ∈ window, nd k) = 43008 :=
  by decide +kernel

private theorem asDims (lowD highD newD : ℕ → ℤ) :
    (∀ k ∈ window, 12 * lowD k = 896 * ((k : ℤ) - 1) - 24 + 8 * wt k) →
      (∀ k ∈ window, highD k = 224 * ((k : ℤ) - 1) - 4) →
        (∀ k ∈ window, newD k = highD k - 2 * lowD k) →
          (∀ k ∈ window, newD k = nd k) ∧
            (∀ k ∈ window, k + 6 ∈ window → newD (k + 6) = newD k + 448) ∧
              (∀ i : Fin 4, newD (![2, 4, 6, 48] i) = (![76, 224, 372, 3508] i : ℤ)) ∧
                (∑ k ∈ window, newD k) = 43008 := by
  intro l h n;
  have eq (k : ℕ) (w : k ∈ window) : newD k = nd k := by
    rw [n k w, h k w]; unfold nd hi lo
    rw [← l k w]; omega
  refine ⟨eq, ?_, ?_, ?_⟩
  · intro k hk hk6; rw [eq k hk, eq _ hk6]; exact checks.1 k hk hk6
  · intro i;
    exact
      (eq _ ((by decide +kernel : ∀ i : Fin 4, (![2, 4, 6, 48] i : ℕ) ∈ window) i)).trans
        (checks.2.1 i)
  · exact (sum_congr rfl fun k hk ↦ eq k hk).trans checks.2.2

/-- **Quadratic newspace dimensions at level two thousand seven**

The even character $\chi(a)=(a/3)(a/223)$ has conductor 669 and is inflated to
$2007=3^2\cdot223$. The levels divisible by its conductor and dividing 2007 are 669 and
2007. The roots of $x^2+x+1$ at 669 are $262,406$, both with character value 1;
there are none at 2007, and neither level has a root of $x^2+1$. Their indices are
$896,2688$ and their local cusp factors have products $4,8$. Write $t=1,0,-1$ for
$k=0,1,2$ modulo 3. Assume the character dimension formulas for even $2\le k\le48$:
$12L=896(k-1)-24+8t$, $U=224(k-1)-4$, and the new dimension is $U-2L$.
A six-weight step adds 448. The new dimensions at weights $2,4,6,48$ are
$76,224,372,3508$; summing the new dimensions over the 24 weights gives 43008.

Source: William A. Stein, [Modular Forms: A Computational Approach](https://wstein.org/books/modform/stein-modform.pdf#page=116),
§6.3 and Example 6.12, pp. 98–102. The weight progression is derived here. -/
public theorem quadratic_newspace_dimensions_at_level_two_thousand_seven :
    let roots (m : ℕ) (a : ℕ) : Finset ℕ :=
      (range m).filter fun x ↦ (x ^ 2 + a * x + 1) % m = 0
    let leg (p a : ℕ) : ℤ :=
      if a % p = 0 then 0
      else if (List.range p).any (fun x ↦ x ^ 2 % p = a % p) then 1 else -1
    let chi (a : ℕ) : ℤ := leg 3 a * leg 223 a
    let psi (m : ℕ) : ℕ :=
      ∏ p ∈ m.primeFactors, ((p + 1) * p ^ (m.primeFactorsList.count p - 1))
    let lam (p r c : ℕ) : ℕ :=
      if 2 * c ≤ r then
        (if r % 2 = 0 then p ^ (r / 2) + p ^ (r / 2 - 1) else 2 * p ^ ((r - 1) / 2))
      else 2 * p ^ (r - c)
    let wt (k : ℕ) : ℤ := if k % 3 = 0 then 1 else if k % 3 = 1 then 0 else -1
    let lo (k : ℕ) : ℤ := (896 * ((k : ℤ) - 1) - 24 + 8 * wt k) / 12
    let hi (k : ℕ) : ℤ := 224 * ((k : ℤ) - 1) - 4
    let window : Finset ℕ := (Icc 2 48).filter fun k ↦ k % 2 = 0
    let nd (k : ℕ) : ℤ := hi k - 2 * lo k
    roots 669 1 = { 262, 406 } ∧
      roots 2007 1 = ∅ ∧
        roots 669 0 = ∅ ∧
          roots 2007 0 = ∅ ∧
            chi 262 = 1 ∧
              chi 406 = 1 ∧
                chi 668 = 1 ∧
                  (∀ d ∈ (669 : ℕ).divisors,
                      (∀ a ∈ range 669, a.Coprime 669 → a % d = 1 % d → chi a = 1) ↔
                        d = 669) ∧
                    ((2007 : ℕ).divisors.filter (fun m ↦ 669 ∣ m)) = { 669, 2007 } ∧
                      psi 669 = 896 ∧
                        psi 2007 = 2688 ∧
                          lam 3 1 1 * lam 223 1 1 = 4 ∧
                            lam 3 2 1 * lam 223 1 1 = 8 ∧
                              ∀ lowD highD newD : ℕ → ℤ,
                                (∀ k ∈ window,
                                    12 * lowD k = 896 * ((k : ℤ) - 1) - 24 + 8 * wt k) →
                                  (∀ k ∈ window, highD k = 224 * ((k : ℤ) - 1) - 4) →
                                    (∀ k ∈ window, newD k = highD k - 2 * lowD k) →
                                      (∀ k ∈ window, newD k = nd k) ∧
                                        (∀ k ∈ window,
                                            k + 6 ∈ window → newD (k + 6) = newD k + 448) ∧
                                          (∀ i : Fin 4,
                                              newD (![2, 4, 6, 48] i) =
                                                (![76, 224, 372, 3508] i : ℤ)) ∧
                                            (∑ k ∈ window, newD k) = 43008 := by
  intro roots leg chi psi lam wt lo hi window nd
  obtain ⟨a, b, c, d, e1, e2, e3, f, g, h, i, j, k⟩ := facts
  exact ⟨a, b, c, d, e1, e2, e3, f, g, h, i, j, k, asDims⟩

end MetaMathlibExt
