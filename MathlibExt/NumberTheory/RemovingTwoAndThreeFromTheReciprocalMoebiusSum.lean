/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Two-prime dilations of a finite Möbius sum -/

namespace MetaMathlibExt
open Finset ArithmeticFunction
private def pref {R : Type} [AddCommMonoid R] (f : ℕ → R) (x : ℕ) :=
  ∑ d ∈ Icc 1 x, f d

private def go {R : Type} [Add R] (f : ℕ → R) (x : ℕ) (v : R) : ℕ → List R
  | 0 => []
  | k + 1 => v :: go f (x + 1) (v + f (x + 1)) k

private theorem walk {R : Type} [AddCommMonoid R] (f : ℕ → R) (x k : ℕ) :
    go f x (pref f x) k = (List.range' x k).map (pref f) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [go, List.range'_succ, List.map_cons,
      show pref f x + f (x + 1) = pref f (x + 1) from (sum_Icc_succ_top (by omega) f).symm,
      ih]

private def cache {R : Type} [AddCommMonoid R] (f : ℕ → R) (bound : ℕ) :=
  (go f 0 0 (bound + 1)).toArray

private theorem atCache {R : Type} [AddCommMonoid R] (f : ℕ → R) {b n : ℕ} (hn : n ≤ b) :
    (cache f b)[n]?.getD 0 = pref f n := by
  have eq : pref f 0 = 0 := by simp [pref]
  unfold cache; rw [← eq, walk];
  simp [List.getElem?_map, List.getElem?_range' (by omega : n < b + 1)]

private def W (q n : ℕ) : ℚ :=
  if n.Coprime q then (moebius n : ℚ) / n else 0

private def m (q n : ℕ) :=
  pref (W q) n

private def v (q n : ℕ) : ℚ :=
  if n ≤ 720 then (cache (W q) 720)[n]?.getD 0 else m q n

private theorem eqv (q : ℕ) : v q = m q := by
  funext n; unfold v; split_ifs with h
  · exact atCache _ h
  · rfl

private def smooth (n : ℕ) :=
  (range 10 ×ˢ range 6).filter (fun t ↦ 2 ^ t.1 * 3 ^ t.2 ≤ n)

private theorem supp (a b n : ℕ) (h : n ≤ 720) : (a, b) ∈ smooth n ↔ 2 ^ a * 3 ^ b ≤ n := by
  simp only [smooth, mem_filter, mem_product, mem_range]; constructor
  · exact fun t ↦ t.2
  · intro t;
    have l : 2 ^ a ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_right _ (pow_pos (by
    decide) _)
    have r : 3 ^ b ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    refine ⟨⟨?_, ?_⟩, t⟩
    · by_contra! e; have u := Nat.pow_le_pow_right (by
      decide : 0 < 2) e
      change 1024 ≤ 2 ^ a at u; omega
    · by_contra! e; have u := Nat.pow_le_pow_right (by
      decide : 0 < 3) e
      change 729 ≤ 3 ^ b at u; omega

private def Test (f g : ℕ → ℚ) :=
  (∀ n ∈ Icc 0 720,
      f n = g n - g (n / 2) / 2 - g (n / 3) / 3 + g (n / 6) / 6 ∧
        g n = ∑ t ∈ smooth n, f (n / (2 ^ t.1 * 3 ^ t.2)) / (2 ^ t.1 * 3 ^ t.2 : ℕ)) ∧
    (∀ n ∈ Icc 1 720, 0 < g n) ∧
      (∀ i : Fin 4,
          g (![6, 12, 30, 60] i) =
            ![4 / 5, 218 / 385, 323370969 / 1078282205,
                58523372751296238872 / 320460058359035439845]
              i) ∧
        g 36 = 9901267787 / 33426748355 ∧
          ∀ n ∈ Icc (30 : ℕ) 720,
            (n : ℚ) * (g n) ^ 2 ≤ 36 * (g 36) ^ 2 ∧
              ((n : ℚ) * (g n) ^ 2 = 36 * (g 36) ^ 2 ↔ n = 36)

private theorem checks : Test (v 1) (v 6) := by unfold Test; decide +kernel

/-- **Removing two and three from the reciprocal Möbius sum**

Set $m_q(N)=\sum_{d=1,\,(d,q)=1}^N\mu(d)/d$ and $m=m_1$. For $0\le N\le720$,
$m(N)=m_6(N)-m_6(\lfloor N/2\rfloor)/2-m_6(\lfloor N/3\rfloor)/3+m_6(\lfloor N/6\rfloor)/6$.
Conversely $m_6(N)=\sum_{2^a3^b\le N}m(\lfloor N/(2^a3^b)\rfloor)/(2^a3^b)$ with
$a,b\ge0$. The sum is empty at zero and has 36 terms at 720. All 720 positive integer
endpoints give $m_6(N)>0$. At $6,12,30,60$ the values are $4/5,218/385,323370969/1078282205$
and $58523372751296238872/320460058359035439845$. On $30\le N\le720$, $Nm_6(N)^2$ is
largest only at 36, where $m_6(36)=9901267787/33426748355$.

Source: Olivier Ramaré, [A Moebius sum](https://arxiv.org/pdf/2308.07632#page=11),
(2), p. 1 and §9, p. 11, the Landau formula. The numerical bounds are finite. -/
public theorem removing_two_and_three_from_the_reciprocal_moebius_sum :
    let m (q n : ℕ) := ∑ d ∈ Icc 1 n, if d.Coprime q then (moebius d : ℚ) / d else 0
    let s (n : ℕ) := (range 10 ×ˢ range 6).filter (fun t : ℕ × ℕ ↦ 2 ^ t.1 * 3 ^ t.2 ≤ n)
    (∀ a b n : ℕ, n ≤ 720 → ((a, b) ∈ s n ↔ 2 ^ a * 3 ^ b ≤ n)) ∧
      (s 720).card = 36 ∧
        (∀ n ∈ Icc 0 720,
            m 1 n = m 6 n - m 6 (n / 2) / 2 - m 6 (n / 3) / 3 + m 6 (n / 6) / 6 ∧
              m 6 n = ∑ t ∈ s n, m 1 (n / (2 ^ t.1 * 3 ^ t.2)) / (2 ^ t.1 * 3 ^ t.2 : ℕ)) ∧
          (∀ n ∈ Icc 1 720, 0 < m 6 n) ∧
            (∀ i : Fin 4,
                m 6 (![6, 12, 30, 60] i) =
                  ![4 / 5, 218 / 385, 323370969 / 1078282205,
                      58523372751296238872 / 320460058359035439845]
                    i) ∧
              m 6 36 = 9901267787 / 33426748355 ∧
                ∀ n ∈ Icc (30 : ℕ) 720,
                  (n : ℚ) * (m 6 n) ^ 2 ≤ 36 * (m 6 36) ^ 2 ∧
                    ((n : ℚ) * (m 6 n) ^ 2 = 36 * (m 6 36) ^ 2 ↔ n = 36) := by
  intro m s
  exact
    ⟨supp, (by decide +kernel : (smooth 720).card = 36),
      Eq.mp (congrArg₂ Test (eqv 1) (eqv 6)) checks⟩

end MetaMathlibExt
