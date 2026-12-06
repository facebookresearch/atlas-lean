/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaDist
public import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity

/-!
# Area generating function by first letter

For $1 \le i \le j$, we solve the first-letter recurrence for words over $\{1,\dots,j\}$
with unit-bounded rises that start at $i$ and end at $j$. Instead of using determinants,
we verify the proposed numerators by a telescoping sum and use uniqueness coefficient by
coefficient. For $j \ge 1$, summing over the first letter gives the area generating function
for all such words ending at $j$. For Catalan words ending at $i ≥ 1$, the unweighted
length series comes from splitting at each last occurrence of the letters $1,…,i$.

## References

* Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According to
  Capacity*, INTEGERS 25 (2025), Article A5, pp. 1–36, Lemma 3, pp. 6–7, equations (4)–(7),
  and Corollary 3, pp. 11–12 (combinatorial proof, p. 12).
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


section LastLetter

open PowerSeries

private def prefixBefore {n : ℕ} (w : Fin (n + 1) → ℕ) (p : Fin (n + 1)) :
    Fin p.val → ℕ := fun j => w ⟨j, by omega⟩

private def suffixAfter {n : ℕ} (w : Fin (n + 1) → ℕ) (p : Fin (n + 1)) :
    Fin (n - p.val) → ℕ := fun j => w ⟨p.val + 1 + j, by omega⟩ - 1

private def joinAtOne {n : ℕ} (p : Fin (n + 1)) (a : Fin p.val → ℕ)
    (b : Fin (n - p.val) → ℕ) : Fin (n + 1) → ℕ := fun j =>
  if h : j.val < p.val then a ⟨j, h⟩
  else if h' : p.val < j.val then b ⟨j.val - (p.val + 1), by omega⟩ + 1
  else 1

-- Including index zero makes the map total; the initial letter of a Catalan word is one.
private def lastOne {n : ℕ} (w : Fin (n + 1) → ℕ) : Fin (n + 1) :=
  (insert 0 (univ.filter fun j => w j = 1)).max' (insert_nonempty ..)

private theorem lastOne_spec {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : w ∈ catalanWords (n + 1)) :
    w (lastOne w) = 1 ∧ ∀ j, lastOne w < j → 1 < w j := by
  obtain ⟨hpos, hzero, _⟩ := (mem_catalanWords_iff w).mp hw
  refine ⟨?_, fun j hj => lt_of_le_of_ne (hpos j) (fun he => ?_)⟩
  · have h := max'_mem (insert 0 (univ.filter fun j => w j = 1)) (insert_nonempty ..)
    rcases mem_insert.mp h with he | he
    · rw [lastOne, he, hzero 0 rfl]
    · exact (mem_filter.mp he).2
  · exact hj.not_ge (le_max' _ j (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, he.symm⟩)))

private theorem lastOne_eq_of_spec {n : ℕ} {w : Fin (n + 1) → ℕ} {p : Fin (n + 1)}
    (hp : w p = 1) (hafter : ∀ j, p < j → 1 < w j) : lastOne w = p := by
  apply le_antisymm
  · apply max'_le
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact Fin.zero_le _
    · by_contra! h
      exact (hafter j h).ne' (mem_filter.mp hj).2
  · exact le_max' _ p (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hp⟩))

private theorem prefixBefore_mem {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : w ∈ catalanWords (n + 1))
    (p : Fin (n + 1)) : prefixBefore w p ∈ catalanWords p := by
  obtain ⟨hpos, hzero, hstep⟩ := (mem_catalanWords_iff w).mp hw
  exact (mem_catalanWords_iff _).mpr ⟨fun j => hpos _, fun j hj => hzero _ hj,
    fun j k h => hstep _ _ h⟩

private theorem suffixAfter_mem {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : w ∈ catalanWords (n + 1)) :
    suffixAfter w (lastOne w) ∈ catalanWords (n - (lastOne w).val) := by
  obtain ⟨hpos, _, hstep⟩ := (mem_catalanWords_iff w).mp hw
  obtain ⟨hp, hafter⟩ := lastOne_spec hw
  let p := lastOne w
  refine (mem_catalanWords_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro j
    have h := hafter ⟨p.val + 1 + j, by omega⟩ (show p.val < p.val + 1 + j by omega)
    simpa [suffixAfter, p] using (Nat.le_sub_one_of_lt h : 1 ≤ w _ - 1)
  · intro j hj
    have h := hafter ⟨p.val + 1 + j, by omega⟩ (show p.val < p.val + 1 + j by omega)
    have h' := hstep p ⟨p.val + 1 + j, by omega⟩ (by simpa using hj)
    change w ⟨p.val + 1 + j, by omega⟩ - 1 = 1
    change 1 < w ⟨p.val + 1 + j, by omega⟩ at h
    change w ⟨p.val + 1 + j, by omega⟩ ≤ w p + 1 at h'
    change w p = 1 at hp
    omega
  · intro j k hjk
    have h := hstep ⟨p.val + 1 + j, by omega⟩ ⟨p.val + 1 + k, by omega⟩
      (by change p.val + 1 + k.val = p.val + 1 + j.val + 1; omega)
    change w ⟨p.val + 1 + k, by omega⟩ - 1 ≤ w ⟨p.val + 1 + j, by omega⟩ - 1 + 1
    omega

private theorem joinAtOne_mem {n : ℕ} (p : Fin (n + 1)) {a : Fin p.val → ℕ}
    {b : Fin (n - p.val) → ℕ} (ha : a ∈ catalanWords p) (hb : b ∈ catalanWords (n - p.val)) :
    joinAtOne p a b ∈ catalanWords (n + 1) := by
  obtain ⟨ha₁, ha₀, haₛ⟩ := (mem_catalanWords_iff a).mp ha
  obtain ⟨hb₁, hb₀, hbₛ⟩ := (mem_catalanWords_iff b).mp hb
  refine (mem_catalanWords_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro j
    unfold joinAtOne
    split
    · exact ha₁ _
    · split <;> omega
  · intro j hj
    by_cases h : j.val < p.val
    · simpa only [joinAtOne, dite_eq_left h] using ha₀ ⟨j, h⟩ hj
    · simp [joinAtOne, h, show ¬p.val < j.val by omega]
  · intro j k hjk
    rcases lt_trichotomy k.val p.val with hk | hk | hk
    · have hj : j.val < p.val := by omega
      simpa only [joinAtOne, dite_eq_left hj, dite_eq_left hk] using haₛ ⟨j, hj⟩ ⟨k, hk⟩ hjk
    · simp [joinAtOne, hk, show j.val < p.val by omega]
    · have hk' : ¬k.val < p.val := by omega
      by_cases hj : p.val < j.val
      · have hj' : ¬j.val < p.val := by omega
        simp only [joinAtOne, dite_eq_right hk', dite_eq_right hj', dite_eq_left hk,
          dite_eq_left hj]
        have h := hbₛ ⟨j.val - (p.val + 1), by omega⟩ ⟨k.val - (p.val + 1), by omega⟩
          (by dsimp; omega)
        omega
      · have hj' : ¬j.val < p.val := by omega
        simp only [joinAtOne, dite_eq_right hk', dite_eq_right hj', dite_eq_right hj,
          dite_eq_left hk]
        rw [hb₀ ⟨k.val - (p.val + 1), by omega⟩ (by dsimp; omega)]

private theorem lastOne_joinAtOne {n : ℕ} (p : Fin (n + 1)) {a : Fin p.val → ℕ}
    {b : Fin (n - p.val) → ℕ} (hb : b ∈ catalanWords (n - p.val)) :
    lastOne (joinAtOne p a b) = p := by
  refine lastOne_eq_of_spec (by simp [joinAtOne]) (fun j hj => ?_)
  have hp : p.val < j.val := hj
  have h := (mem_catalanWords_iff b).mp hb |>.1 ⟨j.val - (p.val + 1), by omega⟩
  simp only [joinAtOne, dite_eq_right (show ¬j.val < p.val by omega), dite_eq_left hp]
  omega

private theorem joinAtOne_prefix_suffix {n : ℕ} {w : Fin (n + 1) → ℕ}
    (hw : w ∈ catalanWords (n + 1)) :
    joinAtOne (lastOne w) (prefixBefore w (lastOne w)) (suffixAfter w (lastOne w)) = w := by
  obtain ⟨h₀, hafter⟩ := lastOne_spec hw
  funext j
  let p := lastOne w
  change joinAtOne p (prefixBefore w p) (suffixAfter w p) j = w j
  rcases lt_trichotomy j.val p.val with hj | hj | hj
  · simp [joinAtOne, hj, prefixBefore]
  · have he : j = p := Fin.ext hj
    subst j
    simpa [joinAtOne, p] using h₀.symm
  · simp only [joinAtOne, dite_eq_right (show ¬j.val < p.val by omega), dite_eq_left hj,
      suffixAfter]
    have he : (⟨p.val + 1 + (j.val - (p.val + 1)), by omega⟩ : Fin (n + 1)) = j :=
      Fin.ext (by dsimp; omega)
    rw [he]
    have h := hafter j (show p < j from hj)
    omega

private theorem prefixBefore_joinAtOne {n : ℕ} (p : Fin (n + 1))
    (a : Fin p.val → ℕ) (b : Fin (n - p.val) → ℕ) : prefixBefore (joinAtOne p a b) p = a := by
  funext j
  simp [prefixBefore, joinAtOne, j.isLt]

private theorem suffixAfter_joinAtOne {n : ℕ} (p : Fin (n + 1))
    (a : Fin p.val → ℕ) (b : Fin (n - p.val) → ℕ) : suffixAfter (joinAtOne p a b) p = b := by
  funext j
  simp [suffixAfter, joinAtOne, show ¬p.val + 1 + j.val < p.val by omega,
    show p.val < p.val + 1 + j.val by omega]

private theorem card_lastOne_fiber {n : ℕ} (p : Fin (n + 1))
    (S : Finset (Fin (n - p.val) → ℕ)) (hS : S ⊆ catalanWords (n - p.val)) :
    ((catalanWords (n + 1)).filter (fun w => lastOne w = p ∧ suffixAfter w p ∈ S)).card =
      (catalanWords p.val).card * S.card := by
  rw [← card_product]
  symm
  apply card_nbij' (fun ab => joinAtOne p ab.1 ab.2) (fun w => (prefixBefore w p, suffixAfter w p))
  · intro ab hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact mem_filter.mpr ⟨joinAtOne_mem p ha (hS hb), lastOne_joinAtOne p (hS hb),
      by rwa [suffixAfter_joinAtOne]⟩
  · intro w hw
    obtain ⟨hw, _, hs⟩ := mem_filter.mp hw
    exact mem_product.mpr ⟨prefixBefore_mem hw p, hs⟩
  · intro ab _
    change (prefixBefore (joinAtOne p ab.1 ab.2) p, suffixAfter (joinAtOne p ab.1 ab.2) p) = ab
    rw [prefixBefore_joinAtOne, suffixAfter_joinAtOne]
  · intro w hw
    have hw' := (mem_filter.mp hw).1
    have hp := (mem_filter.mp hw).2.1
    subst p
    exact joinAtOne_prefix_suffix hw'


private theorem card_ending_zero (i : ℕ) : (wordsEndingIn (catalanWords 0) i).card = 0 := by
  rw [card_eq_zero]
  ext w
  simp [mem_wordsEndingIn_iff]

private theorem card_catalanWords_zero : (catalanWords 0).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨Fin.elim0, ?_⟩
  ext w
  simp [mem_catalanWords_iff, Subsingleton.elim w Fin.elim0]

/-- Let `S p ⊆ catalanWords (n - p)` for each `p : Fin (n + 1)`, and let `T` consist of the
Catalan words `w` of length `n + 1` with `suffixAfter w (lastOne w) ∈ S (lastOne w)`, where
`suffixAfter w (lastOne w)` is the word of letters after the last `1`, each decreased by `1`.
Splitting at the last `1` gives `#T = ∑ p, #(catalanWords p) * #(S p)`. -/
private theorem card_eq_sum_lastOne {n : ℕ} (S : ∀ p : Fin (n + 1), Finset (Fin (n - p.val) → ℕ))
    (hS : ∀ p, S p ⊆ catalanWords (n - p.val)) (T : Finset (Fin (n + 1) → ℕ))
    (hT : ∀ w, w ∈ T ↔ w ∈ catalanWords (n + 1) ∧ suffixAfter w (lastOne w) ∈ S (lastOne w)) :
    T.card = ∑ p : Fin (n + 1), (catalanWords p.val).card * (S p).card := by
  rw [card_eq_sum_card_fiberwise (f := lastOne) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun p _ => ?_
  convert card_lastOne_fiber p (S p) (hS p) using 2
  ext w
  simp only [mem_filter, hT]
  aesop

private theorem card_catalanWords_succ (n : ℕ) : (catalanWords (n + 1)).card =
    ∑ p : Fin (n + 1), (catalanWords p.val).card * (catalanWords (n - p.val)).card :=
  card_eq_sum_lastOne (fun p => catalanWords (n - p.val)) (fun _ => Subset.refl _)
    (catalanWords (n + 1)) fun _ => ⟨fun hw => ⟨hw, suffixAfter_mem hw⟩, And.left⟩

private theorem card_catalanWords (n : ℕ) : (catalanWords n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using card_catalanWords_zero
    | succ n =>
      rw [card_catalanWords_succ, catalan_succ]
      exact sum_congr rfl fun p _ => by rw [ih p (by omega), ih (n - p.val) (by omega)]

private theorem card_ending_one (n : ℕ) :
    (wordsEndingIn (catalanWords (n + 1)) 1).card = (catalanWords n).card := by
  rw [card_eq_sum_lastOne (fun p => (catalanWords (n - p.val)).filter fun _ => p = Fin.last n)
    (fun _ => filter_subset _ _) (wordsEndingIn (catalanWords (n + 1)) 1) fun w => ?_]
  · simp [apply_ite card]
    rw [Nat.sub_self, card_catalanWords_zero, mul_one]
  · rw [mem_wordsEndingIn_iff]
    refine and_congr_right fun hw => ?_
    simp only [mem_filter, suffixAfter_mem hw, true_and]
    exact ⟨fun ⟨_, hx⟩ => lastOne_eq_of_spec hx fun j hj => (hj.not_ge (Fin.le_last j)).elim,
      fun hp => ⟨n.succ_pos, (hp ▸ (lastOne_spec hw).1 : w (Fin.last n) = 1)⟩⟩

private theorem mem_wordsEndingIn_suffixAfter {n i : ℕ} {w : Fin (n + 1) → ℕ}
    (hw : w ∈ catalanWords (n + 1)) :
    suffixAfter w (lastOne w) ∈ wordsEndingIn (catalanWords (n - (lastOne w).val)) (i + 1) ↔
      w (Fin.last n) = i + 2 := by
  have hp := (lastOne w).isLt
  rw [mem_wordsEndingIn_iff, and_iff_right (suffixAfter_mem hw)]
  have hlast : lastOne w = Fin.last n → w (Fin.last n) = 1 :=
    fun h => h ▸ (lastOne_spec hw).1
  have eq (h : 0 < n - (lastOne w).val) :
      suffixAfter w (lastOne w) ⟨n - (lastOne w).val - 1, by omega⟩ = w (Fin.last n) - 1 := by
    unfold suffixAfter
    congr 2
    apply Fin.ext
    dsimp
    omega
  constructor
  · rintro ⟨h, he⟩
    rw [eq h] at he
    omega
  · intro he
    have h : 0 < n - (lastOne w).val := by
      by_contra! hz
      have hp' : lastOne w = Fin.last n := Fin.ext (by simp; omega)
      have := hlast hp'
      omega
    exact ⟨h, by rw [eq h, he]; omega⟩

private theorem card_ending_succ_succ (n i : ℕ) :
    (wordsEndingIn (catalanWords (n + 1)) (i + 2)).card =
      ∑ p : Fin (n + 1), (catalanWords p.val).card *
        (wordsEndingIn (catalanWords (n - p.val)) (i + 1)).card := by
  refine card_eq_sum_lastOne (fun p => wordsEndingIn (catalanWords (n - p.val)) (i + 1))
    (fun _ _ h => (mem_wordsEndingIn_iff.mp h).1) (wordsEndingIn (catalanWords (n + 1)) (i + 2))
    fun w => ?_
  rw [mem_wordsEndingIn_iff]
  exact and_congr_right fun hw => by simp [mem_wordsEndingIn_suffixAfter hw, Fin.last]

private def endingCountSeries (i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((wordsEndingIn (catalanWords n) i).card : ℤ)

private theorem endingCountSeries_one : endingCountSeries 1 =
    PowerSeries.X * PowerSeries.mk (fun n => (catalan n : ℤ)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [endingCountSeries, card_ending_zero]
  | succ n => simp [endingCountSeries, card_ending_one, card_catalanWords]

private theorem endingCountSeries_succ_succ (i : ℕ) : endingCountSeries (i + 2) =
    PowerSeries.X * (PowerSeries.mk (fun n => (catalan n : ℤ)) * endingCountSeries (i + 1)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [endingCountSeries, card_ending_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
    simp only [endingCountSeries, PowerSeries.coeff_mk, card_ending_succ_succ, card_catalanWords,
      Nat.cast_sum, Nat.cast_mul]
    let f (l r : ℕ) : ℤ := (catalan l : ℤ) * (wordsEndingIn (catalanWords r) (i + 1)).card
    change (∑ p : Fin (n + 1), f p (n - p.val)) = ∑ p ∈ antidiagonal n, f p.1 p.2
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f n,
      Fin.sum_univ_eq_sum_range (fun p => f p (n - p))]

/-- **Generating function of Catalan words by last letter.** Let $C(x) = \sum_{n \ge 0} C_n x^n$
be the generating function of the Catalan numbers $C_n$. For every $i \ge 1$, let $a_{n,i}$ be the
number of Catalan words of length $n$ whose last letter is $i$. Then, as formal power series with
integer coefficients, $\sum_{n \ge 0} a_{n,i} x^n = x^i C(x)^i$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Corollary 3 (`integers-2025-A5-cor-3`). -/
public theorem catalanWordsEndingIn_genFun (i : ℕ) (hi : 1 ≤ i) :
    PowerSeries.mk (fun n => ((wordsEndingIn (catalanWords n) i).card : ℤ)) =
      PowerSeries.X ^ i * PowerSeries.mk (fun n => (catalan n : ℤ)) ^ i := by
  change endingCountSeries i = _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  clear hi
  let C := PowerSeries.mk (fun n => (catalan n : ℤ))
  change endingCountSeries (j + 1) = PowerSeries.X ^ (j + 1) * C ^ (j + 1)
  induction j with
  | zero =>
    change endingCountSeries 1 = PowerSeries.X ^ 1 * C ^ 1
    simpa only [pow_one] using endingCountSeries_one
  | succ j ih =>
    change endingCountSeries (j + 2) = PowerSeries.X ^ (j + 1 + 1) * C ^ (j + 1 + 1)
    rw [endingCountSeries_succ_succ, ih]
    change PowerSeries.X * (C * (PowerSeries.X ^ (j + 1) * C ^ (j + 1))) = _
    rw [pow_succ (PowerSeries.X : PowerSeries ℤ) (j + 1), pow_succ C (j + 1)]
    ac_rfl

end LastLetter

end MetaMathlibExt
