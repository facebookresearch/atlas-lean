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

/-! # Even nebentypus dimensions and elliptic corrections at level sixty-five -/

namespace MetaMathlibExt
open Finset

private def chars : Finset (Fin 4 × Fin 12) :=
  univ.filter fun z ↦ (z.1.val + z.2.val) % 2 = 0

private def a4 : Finset ℕ :=
  (range 65).filter fun x ↦ (x ^ 2 + 1) % 65 = 0

private def a3 : Finset ℕ :=
  (range 65).filter fun x ↦ (x ^ 2 + x + 1) % 65 = 0

private def log2p (p x : ℕ) : ℕ :=
  ((List.range (p - 1)).find? (fun j ↦ 2 ^ j % p = x % p)).getD 0

private def phase (z : Fin 4 × Fin 12) (x : ℕ) : ℕ :=
  (3 * z.1.val * log2p 5 x + z.2.val * log2p 13 x) % 12

private def corr (z : Fin 4 × Fin 12) : ℤ :=
  ∑ x ∈ a4, (if phase z x = 0 then (1 : ℤ) else -1)

private def dim (k : ℕ) (z : Fin 4 × Fin 12) : ℤ :=
  7 * ((k : ℤ) - 1) - 2 + (if k % 4 = 0 then corr z else -corr z) / 4 +
    (if k = 2 ∧ z = (0, 0) then 1 else 0)

private def hist (d : ℕ → (Fin 4 × Fin 12) → ℤ) (k : ℕ) (v : ℤ) : Fin 3 → ℕ := fun i ↦
  (chars.filter fun z ↦ d k z = v + (i.val : ℤ)).card

private def weights : Fin 4 → ℕ :=
  ![2, 4, 6, 12]

private def low : Fin 4 → ℤ :=
  ![4, 18, 32, 74]

private theorem rootsAndCorrections :
    chars.card = 24 ∧
      a4 = { 8, 18, 47, 57 } ∧
        a3 = ∅ ∧
          (∀ z ∈ chars, ∀ x ∈ a4, phase z x = 0 ∨ phase z x = 6) ∧
            (∀ z ∈ chars,
                corr z =
                  if z.1.val % 2 = 1 then 0 else 4 * (-1 : ℤ) ^ ((z.1.val + z.2.val) / 2)) ∧
              (∀ i : Fin 3,
                (chars.filter (fun z ↦ corr z = (![-4, 0, 4] i : ℤ))).card = ![6, 12, 6] i) :=
  by decide +kernel

private theorem values :
    (∀ i : Fin 4,
        hist dim (weights i) (low i) =
          ![![5, 13, 6], ![6, 12, 6], ![6, 12, 6], ![6, 12, 6]] i) ∧
      ∀ i : Fin 4, (∑ z ∈ chars, dim (weights i) z) = (![121, 456, 792, 1800] i : ℤ) :=
  by decide +kernel

private theorem specialize (d : ℕ → (Fin 4 × Fin 12) → ℤ)
    (h : ∀ (k : ℕ) (z : Fin 4 × Fin 12), 2 ≤ k → k % 2 = 0 → z ∈ chars → d k z = dim k z) :
    (∀ i : Fin 4,
        hist d (weights i) (low i) =
          ![![5, 13, 6], ![6, 12, 6], ![6, 12, 6], ![6, 12, 6]] i) ∧
      ∀ i : Fin 4, (∑ z ∈ chars, d (weights i) z) = (![121, 456, 792, 1800] i : ℤ) := by
  have e (i : Fin 4) (z) (hz : z ∈ chars) : d (weights i) z = dim (weights i) z :=
    h _ _ ((by decide +kernel : ∀ j : Fin 4, 2 ≤ weights j) i)
      ((by decide +kernel : ∀ j : Fin 4, weights j % 2 = 0) i) hz
  constructor
  · intro i; apply Eq.trans _ (values.1 i); funext t; apply congrArg Finset.card;
    exact filter_congr fun z hz ↦ by rw [e i z hz]
  · intro i; exact (sum_congr rfl fun z hz ↦ e i z hz).trans (values.2 i)

/-- **Even nebentypus dimensions and elliptic corrections at level sixty-five**

Index the characters by $(a,b)$ modulo $(4,12)$, using 2 as generator at 5 and 13.
There are 24 with $a+b$ even. The fourth-root correction uses $x^2+1=0$ at
$x=8,18,47,57$ modulo 65; there are no roots of $x^2+x+1$. In twelfths of a full turn
the character argument is $3a\log_2(x\bmod5)+b\log_2(x\bmod13)$ modulo 12.
On the four roots its values are $0,6$, corresponding to $+1,-1$. Their sum $s$ is zero
for odd $a$ and equals $4(-1)^{(a+b)/2}$ for even $a$. The frequencies of $-4,0,4$
are $6,12,6$. Assuming the even-weight dimension formula
$7(k-1)-2+(-1)^{k/2}s/4+[k=2,\chi=1]$, the dimensions at weights $2,4,6,12$ lie in
$[4,6],[18,20],[32,34],[74,76]$ respectively. The three multiplicities in increasing
order are $5,13,6$ at weight two and $6,12,6$ at the other weights; their weighted
totals are $121,456,792,1800$.

Source: William A. Stein, [Modular Forms: A Computational Approach](https://wstein.org/books/modform/stein-modform.pdf#page=112),
§6.3, pp. 98–100 and Proposition 6.6, pp. 96–97. The level-65 counts are derived here. -/
public theorem even_nebentypus_dimensions_and_elliptic_corrections_at_level_sixty_five :
    let chars : Finset (Fin 4 × Fin 12) := univ.filter fun z ↦ (z.1.val + z.2.val) % 2 = 0
    let a4 : Finset ℕ := (range 65).filter fun x ↦ (x ^ 2 + 1) % 65 = 0
    let a3 : Finset ℕ := (range 65).filter fun x ↦ (x ^ 2 + x + 1) % 65 = 0
    let log2p (p x : ℕ) : ℕ := ((List.range (p - 1)).find? (fun j ↦ 2 ^ j % p = x % p)).getD 0
    let phase (z : Fin 4 × Fin 12) (x : ℕ) : ℕ :=
      (3 * z.1.val * log2p 5 x + z.2.val * log2p 13 x) % 12
    let corr (z : Fin 4 × Fin 12) : ℤ := ∑ x ∈ a4, (if phase z x = 0 then (1 : ℤ) else -1)
    let dim (k : ℕ) (z : Fin 4 × Fin 12) : ℤ :=
      7 * ((k : ℤ) - 1) - 2 + (if k % 4 = 0 then corr z else -corr z) / 4 +
        (if k = 2 ∧ z = (0, 0) then 1 else 0)
    let hist (d : ℕ → (Fin 4 × Fin 12) → ℤ) (k : ℕ) (v : ℤ) : Fin 3 → ℕ := fun i ↦
      (chars.filter fun z ↦ d k z = v + (i.val : ℤ)).card
    let weights : Fin 4 → ℕ := ![2, 4, 6, 12]
    let low : Fin 4 → ℤ := ![4, 18, 32, 74]
    chars.card = 24 ∧
      a4 = { 8, 18, 47, 57 } ∧
        a3 = ∅ ∧
          (∀ z ∈ chars, ∀ x ∈ a4, phase z x = 0 ∨ phase z x = 6) ∧
            (∀ z ∈ chars,
                corr z =
                  if z.1.val % 2 = 1 then 0 else 4 * (-1 : ℤ) ^ ((z.1.val + z.2.val) / 2)) ∧
              (∀ i : Fin 3,
                  (chars.filter (fun z ↦ corr z = (![-4, 0, 4] i : ℤ))).card =
                    ![6, 12, 6] i) ∧
                ∀ d : ℕ → (Fin 4 × Fin 12) → ℤ,
                  (∀ (k : ℕ) (z : Fin 4 × Fin 12),
                      2 ≤ k → k % 2 = 0 → z ∈ chars → d k z = dim k z) →
                    (∀ i : Fin 4,
                        hist d (weights i) (low i) =
                          ![![5, 13, 6], ![6, 12, 6], ![6, 12, 6], ![6, 12, 6]] i) ∧
                      ∀ i : Fin 4,
                        (∑ z ∈ chars, d (weights i) z) = (![121, 456, 792, 1800] i : ℤ) := by
  intro chars a4 a3 log2p phase corr dim hist weights low
  obtain ⟨a, b, c, e, f, g⟩ := rootsAndCorrections
  exact ⟨a, b, c, e, f, g, specialize⟩

end MetaMathlibExt
