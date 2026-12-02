/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaDist

/-!
# Area generating function by first letter

For $1 \le i \le j$, we solve the first-letter recurrence for words over $\{1,\dots,j\}$
with unit-bounded rises that start at $i$ and end at $j$. Instead of using determinants,
we verify the proposed numerators by a telescoping sum and use uniqueness coefficient by
coefficient. For $j \ge 1$, summing over the first letter gives the area generating function
for all such words ending at $j$.

## References

* Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According to
  Capacity*, INTEGERS 25 (2025), Article A5, pp. 1–36, Lemma 3, pp. 6–7, equations (4)–(7).
  https://math.colgate.edu/~integers/z5/z5.pdf
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-- **Denominator polynomials for the area of words with unit-bounded rises.** The polynomials
$d_j(x; q)$, viewed as formal power series in $x$ over $\mathbb{Z}[q]$, are defined by $d_0 = 1$,
$d_1 = 1 - xq$, $d_2 = 1 - xq - xq^2$ and
$d_j = (1 - xq^j)\, d_{j-1} - x^2 q^{2j-1} d_{j-3}$ for $j \ge 3$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 3, recurrence (4). -/
public noncomputable def catalanGrowthDen : ℕ → PowerSeries ℤ[X]
  | 0 => 1
  | 1 => 1 - PowerSeries.C X * PowerSeries.X
  | 2 => 1 - PowerSeries.C X * PowerSeries.X - PowerSeries.C (X ^ 2) * PowerSeries.X
  | j + 3 => (1 - PowerSeries.C (X ^ (j + 3)) * PowerSeries.X) * catalanGrowthDen (j + 2) -
      PowerSeries.C (X ^ (2 * j + 5)) * PowerSeries.X ^ 2 * catalanGrowthDen j

/-- **The area denominators have constant term one.** For every $j \ge 0$, the power series
$d_j(x; q)$ in $x$ over $\mathbb{Z}[q]$ defined by $d_0 = 1$, $d_1 = 1 - xq$, $d_2 = 1 - xq - xq^2$
and $d_j = (1 - xq^j) d_{j-1} - x^2 q^{2j-1} d_{j-3}$ for $j \ge 3$ has constant term $1$.

Consequently every $d_j(x; q)$ is invertible as a power series in $x$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 3, recurrence (4). -/
public theorem constantCoeff_catalanGrowthDen :
    ∀ j, PowerSeries.constantCoeff (catalanGrowthDen j) = 1
  | 0 => by simp [catalanGrowthDen]
  | 1 => by simp [catalanGrowthDen]
  | 2 => by simp [catalanGrowthDen]
  | j + 3 => by
    simp [catalanGrowthDen, constantCoeff_catalanGrowthDen (j + 2)]

end

open Finset

private abbrev AreaSeries := PowerSeries ℤ[X]

private noncomputable def riseWeight (i : ℕ) : AreaSeries :=
  PowerSeries.C (X ^ i) * PowerSeries.X

private theorem coeff_succ_riseWeight_mul (n i : ℕ) (f : AreaSeries) :
    PowerSeries.coeff (n + 1) (riseWeight i * f) = X ^ i * PowerSeries.coeff n f := by
  rw [riseWeight, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

-- The two-step form of the denominator recurrence is what makes the prefix sums telescope.
private theorem growthDen_step (k : ℕ) :
    catalanGrowthDen (k + 2) = catalanGrowthDen (k + 1) -
      riseWeight (k + 2) * catalanGrowthDen k := by
  induction k with
  | zero => simp [catalanGrowthDen, riseWeight]
  | succ k ih =>
    have hweight : riseWeight (k + 3) * riseWeight (k + 2) =
        PowerSeries.C (X ^ (2 * k + 5)) * PowerSeries.X ^ 2 := by
      rw [riseWeight, riseWeight, show 2 * k + 5 = (k + 3) + (k + 2) by omega,
        pow_add (X : ℤ[X]) (k + 3) (k + 2), map_mul]
      ring
    calc
      catalanGrowthDen (k + 3) = (1 - riseWeight (k + 3)) * catalanGrowthDen (k + 2) -
          (riseWeight (k + 3) * riseWeight (k + 2)) * catalanGrowthDen k := by
        rw [hweight, riseWeight, catalanGrowthDen]
      _ = catalanGrowthDen (k + 2) - riseWeight (k + 3) * catalanGrowthDen (k + 1) := by
        rw [ih]
        ring

-- Weight of the compulsory consecutive letters i, i + 1, ..., j.
private noncomputable def tailWeight (j i : ℕ) : AreaSeries :=
  PowerSeries.C (X ^ ((j + 1).choose 2 - i.choose 2)) * PowerSeries.X ^ (j + 1 - i)

private theorem tailWeight_step {j i : ℕ} (hij : i ≤ j) :
    tailWeight j i = riseWeight i * tailWeight j (i + 1) := by
  have hchoose : (i + 1).choose 2 = i + i.choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
  have hle : (i + 1).choose 2 ≤ (j + 1).choose 2 :=
    Nat.choose_le_choose 2 (Nat.succ_le_succ hij)
  have he : (j + 1).choose 2 - i.choose 2 = i + ((j + 1).choose 2 - (i + 1).choose 2) := by
    omega
  have hn : j + 1 - i = 1 + (j + 1 - (i + 1)) := by omega
  rw [tailWeight, tailWeight, he, hn, pow_add, map_mul, pow_add, pow_one, riseWeight]
  ring

private theorem tailWeight_last (j : ℕ) : tailWeight j j = riseWeight j := by
  have h : tailWeight j (j + 1) = 1 := by simp [tailWeight]
  rw [tailWeight_step le_rfl, h, mul_one]

private noncomputable def areaNumerator (j i : ℕ) : AreaSeries :=
  tailWeight j i * catalanGrowthDen (i - 1)

private theorem sum_areaNumerator {j : ℕ} (k : ℕ) (hk : k + 2 ≤ j) :
    ∑ h ∈ Icc 1 (k + 2), areaNumerator j h = tailWeight j (k + 2) * catalanGrowthDen k := by
  induction k with
  | zero =>
    rw [sum_Icc_succ_top (by decide : 1 ≤ 1 + 1), Icc_self, sum_singleton]
    simp only [areaNumerator, Nat.reduceSubDiff, catalanGrowthDen, mul_one]
    rw [tailWeight_step (show 1 ≤ j by omega)]
    simp only [riseWeight, pow_one]
    ring
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 2 + 1), ih (by omega),
      tailWeight_step (show k + 2 ≤ j by omega)]
    simp only [areaNumerator, Nat.add_sub_cancel]
    rw [growthDen_step k]
    ring

private theorem areaNumerator_rec {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    areaNumerator j i = riseWeight i * ((if j = i then catalanGrowthDen j else 0) +
      ∑ h ∈ Icc 1 (min j (i + 1)), areaNumerator j h) := by
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left (rfl : i = i), min_eq_left (Nat.le_succ i), areaNumerator, tailWeight_last]
    congr 1
    by_cases h : i = 1
    · subst i
      simp only [Icc_self, sum_singleton, areaNumerator, Nat.sub_self, tailWeight_last,
        catalanGrowthDen, mul_one, riseWeight, pow_one]
      ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      change catalanGrowthDen (k + 1) = _
      rw [sum_areaNumerator k le_rfl, tailWeight_last, growthDen_step]
      ring
  · have hlt : i + 1 ≤ j := by omega
    simp only [ite_eq_right hji, zero_add, min_eq_right hlt]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [sum_areaNumerator k hlt, areaNumerator, tailWeight_step hij, Nat.add_sub_cancel, mul_assoc]

private noncomputable def growthSeries (j i : ℕ) : AreaSeries :=
  PowerSeries.mk (fun n => catalanGrowthAreaDist n j i)

private theorem growthSeries_rec {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    growthSeries j i = riseWeight i * ((if j = i then 1 else 0) +
      ∑ h ∈ Icc 1 (min j (i + 1)), growthSeries j h) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [growthSeries, catalanGrowthAreaDist_length_zero, riseWeight,
      PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_riseWeight_mul]
    simp only [growthSeries, PowerSeries.coeff_mk, map_add, map_sum,
      apply_ite (PowerSeries.coeff n), PowerSeries.coeff_one, map_zero]
    cases n with
    | zero =>
      simpa [catalanGrowthAreaDist_length_zero] using
        (catalanGrowthAreaDist_succ 2 j i le_rfl hi hij).2
    | succ n =>
      have hcut : (∑ h ∈ Icc 1 (min j (i + 1)), catalanGrowthAreaDist (n + 1) j h) =
          ∑ h ∈ Icc 1 (i + 1), catalanGrowthAreaDist (n + 1) j h := by
        refine Finset.sum_subset (Icc_subset_Icc le_rfl (min_le_right ..)) ?_
        intro h hh hnmem
        simp only [mem_Icc] at hh hnmem
        exact catalanGrowthAreaDist_first_gt (by omega)
      rw [hcut]
      simpa using (catalanGrowthAreaDist_succ (n + 2) j i (by omega) hi hij).1

-- Multiplication by the denominator preserves the recurrence with the source term scaled.
private theorem scaled_growthSeries_rec {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    growthSeries j i * catalanGrowthDen j =
      riseWeight i * ((if j = i then catalanGrowthDen j else 0) +
        ∑ h ∈ Icc 1 (min j (i + 1)), growthSeries j h * catalanGrowthDen j) := by
  rw [growthSeries_rec hi hij, mul_assoc, add_mul, sum_mul]
  split <;> simp

-- Each coefficient on the right is determined by the preceding degree.
private theorem eq_of_growthSeries_rec {j : ℕ} {a b : ℕ → AreaSeries} (s : ℕ → AreaSeries)
    (ha : ∀ i, 1 ≤ i → i ≤ j → a i = riseWeight i * (s i + ∑ h ∈ Icc 1 (min j (i + 1)), a h))
    (hb : ∀ i, 1 ≤ i → i ≤ j → b i = riseWeight i * (s i + ∑ h ∈ Icc 1 (min j (i + 1)), b h))
    {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : a i = b i := by
  suffices ∀ n i, 1 ≤ i → i ≤ j → PowerSeries.coeff n (a i) = PowerSeries.coeff n (b i) from
    PowerSeries.ext fun n => this n i hi hij
  intro n
  induction n with
  | zero =>
    intro i hi hij
    rw [ha i hi hij, hb i hi hij]
    simp [riseWeight, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n ih =>
    intro i hi hij
    rw [ha i hi hij, hb i hi hij, coeff_succ_riseWeight_mul, coeff_succ_riseWeight_mul]
    simp only [map_add, map_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro h hh
    obtain ⟨hh₁, hh₂⟩ := mem_Icc.mp hh
    exact ih h hh₁ (hh₂.trans (min_le_left ..))

/-- **Area generating function of words with unit-bounded rises, by first letter.** For natural
numbers $i$ and $j$ with $1 \le i \le j$ and for $n \ge 0$, let $c(n, j, i; q) \in \mathbb{Z}[q]$
be the area distribution of the words of length $n$ with letters in $\{1, \dots, j\}$, each letter
at most one more than the letter before it, that begin with $i$ and end with $j$: the sum of
$q^{\mathrm{area}(w)}$ over these words $w$, where $\mathrm{area}(w)$ is the sum of the letters
of $w$. Let $d_0, d_1, \dots$ be the power series in $x$ over $\mathbb{Z}[q]$ defined by
$d_0 = 1$, $d_1 = 1 - xq$, $d_2 = 1 - xq - xq^2$ and
$d_k = (1 - xq^k)\, d_{k-1} - x^2 q^{2k-1} d_{k-3}$ for $k \ge 3$; each $d_k$ has constant term
$1$, so it is invertible. Then, as formal power series in $x$ over $\mathbb{Z}[q]$,
$$\sum_{n \ge 0} c(n, j, i; q)\, x^n =
x^{j-i+1} q^{\binom{j+1}{2} - \binom{i}{2}}\, \frac{d_{i-1}(x; q)}{d_j(x; q)}.$$

The term for $n = 0$ is zero, since there are no words of length $0$ that end with $j$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 3 (`integers-2025-A5-lem-3`). -/
public theorem catalanGrowthAreaDist_genFun (j i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
    PowerSeries.mk (fun n => catalanGrowthAreaDist n j i) =
      PowerSeries.C (X ^ ((j + 1).choose 2 - i.choose 2)) * PowerSeries.X ^ (j - i + 1) *
        catalanGrowthDen (i - 1) * PowerSeries.invOfUnit (catalanGrowthDen j) 1 := by
  have hnumerator : growthSeries j i * catalanGrowthDen j = areaNumerator j i :=
    eq_of_growthSeries_rec (fun h => if j = h then catalanGrowthDen j else 0)
      (fun _ => scaled_growthSeries_rec) (fun _ => areaNumerator_rec) hi hij
  change growthSeries j i = _
  have hinv := PowerSeries.mul_invOfUnit (catalanGrowthDen j) 1
    (by simpa using constantCoeff_catalanGrowthDen j)
  calc
    growthSeries j i = (growthSeries j i * catalanGrowthDen j) *
        PowerSeries.invOfUnit (catalanGrowthDen j) 1 := by rw [mul_assoc, hinv, mul_one]
    _ = _ := by rw [hnumerator, areaNumerator, tailWeight, show j + 1 - i = j - i + 1 by omega]

/-- **Area generating function of words with unit-bounded rises ending in their maximum.** For
natural numbers $n$ and $j$, let $\mathcal{C}_{n,j}$ be the set of words $w = w_1 \cdots w_n$ with
letters in $\{1, \dots, j\}$, each letter at most one more than the letter before it, and last
letter $j$, and let $c(n, j; q) \in \mathbb{Z}[q]$ be the sum of $q^{w_1 + \cdots + w_n}$ over
$w \in \mathcal{C}_{n,j}$. Let the formal power series $d_k(x; q)$ in $x$ over $\mathbb{Z}[q]$ be
defined by $d_0 = 1$, $d_1 = 1 - xq$, $d_2 = 1 - xq - xq^2$ and
$d_k = (1 - xq^k)\, d_{k-1} - x^2 q^{2k-1} d_{k-3}$ for $k \ge 3$. For every natural number
$j \ge 1$, in formal power series in $x$ over $\mathbb{Z}[q]$,
$$\sum_{n \ge 0} c(n, j; q)\, x^n =
\frac{1}{d_j(x; q)} \sum_{i=1}^{j} x^{j-i+1} q^{\binom{j+1}{2} - \binom{i}{2}} d_{i-1}(x; q).$$

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 3 (`integers-2025-A5-lem-3`). -/
public theorem catalanGrowthWords_areaDist_genFun (j : ℕ) (hj : 1 ≤ j) :
    PowerSeries.mk (fun n => areaDist (catalanGrowthWords n j)) =
      PowerSeries.invOfUnit (catalanGrowthDen j) 1 *
        ∑ i ∈ Finset.Icc 1 j,
          PowerSeries.C (X ^ ((j + 1).choose 2 - i.choose 2)) * PowerSeries.X ^ (j - i + 1) *
            catalanGrowthDen (i - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  calc
    _ = ∑ i ∈ Finset.Icc 1 (a + 1), growthSeries (a + 1) i := by
      apply PowerSeries.ext
      intro n
      simpa only [growthSeries, PowerSeries.coeff_mk, map_sum] using
        areaDist_catalanGrowthWords_eq_sum n (a + 1)
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi, hij⟩ := Finset.mem_Icc.mp hi
      rw [growthSeries, catalanGrowthAreaDist_genFun (a + 1) i hi hij, mul_comm]

end MetaMathlibExt
