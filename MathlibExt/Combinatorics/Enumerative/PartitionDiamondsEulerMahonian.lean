/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Set.Card
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.Tactic.Ring

/-!
# Recursion for the Euler–Mahonian polynomials

Inserting the smallest letter into a permutation gives the recurrence for the joint generating
polynomial of its descent number and major index. We also define the bivariate generating
series that counts multifold partition diamonds by fold sum and link sum.

`multifoldPartitionDiamond_genFun` proves the varying-fold product formula. A link increment
raises every subsequent part, so the proof separates the initial link and then removes each
block measured from its lower link. `partitionDiamond_genFun` is its equal-fold specialization.
For Schmidt weights, only links count: stable sorting in each fold gives the Eulerian numerator.
A positive link at index k contributes at least k + 1 to the weight, so only finitely many
blocks enter in each degree.

## References

* Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds Revisited*,
  INTEGERS 26 (2026), [Article A13](https://math.colgate.edu/~integers/aa13/aa13.pdf), Theorems 2–3.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Value of a permutation at a natural position.** For a permutation $\tau$ of
$\{0, 1, \dots, d - 1\}$ and a natural number $j$, this is the natural number $\tau(j)$ when
$j < d$, and $0$ when $j \ge d$. It is used to read off descents.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 1 (descent statistics). -/
public def permValueAt {d : ℕ} (τ : Equiv.Perm (Fin d)) (j : ℕ) : ℕ :=
  if h : j < d then τ ⟨j, h⟩ else 0

/-- **Descent set of a permutation.** For a permutation $\tau$ of $\{0, 1, \dots, d - 1\}$, the
descent set is $\mathrm{Des}(\tau) = \{p \in \{1, \dots, d - 1\} : \tau(p - 1) > \tau(p)\}$. If
$\tau$ is read as the permutation $p \mapsto \tau(p - 1) + 1$ of $\{1, \dots, d\}$, this is the
usual descent set: the positions $p$, numbered from $1$, where the value at $p$ exceeds the
value at $p + 1$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 1. -/
public def permDescentSet {d : ℕ} (τ : Equiv.Perm (Fin d)) : Finset ℕ :=
  ((Finset.range (d - 1)).filter fun j => permValueAt τ (j + 1) < permValueAt τ j).map
    ⟨(· + 1), add_left_injective 1⟩

/-- **Number of descents from the descent set.** For a permutation $\tau$ of
$\{0, 1, \dots, d - 1\}$, the number of descents $\mathrm{des}(\tau) = |\mathrm{Des}(\tau)|$ is the
number of elements of the descent set $\mathrm{Des}(\tau)$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 1. -/
public def permDes {d : ℕ} (τ : Equiv.Perm (Fin d)) : ℕ := (permDescentSet τ).card

/-- **Major index of a permutation.** For a permutation $\tau$ of $\{0, 1, \dots, d - 1\}$, the
major index is $\mathrm{maj}(\tau) = \sum_{p \in \mathrm{Des}(\tau)} p$, the sum of the
positions, numbered from $1$, in the descent set $\mathrm{Des}(\tau)$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 1. -/
public def permMaj {d : ℕ} (τ : Equiv.Perm (Fin d)) : ℕ := ∑ j ∈ permDescentSet τ, j

/-- **Euler–Mahonian polynomial.** For a natural number $d$ and elements $x, y$ of a commutative
ring, the Euler–Mahonian polynomial evaluated at $(x, y)$ is
$E_d(x, y) = \sum_{\tau \in S_d} x^{\operatorname{des}(\tau)} y^{\operatorname{maj}(\tau)}$,
where $\operatorname{des}(\tau)$ is the number of descents and $\operatorname{maj}(\tau)$ the
major index of the permutation $\tau$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 1. -/
public def eulerMahonian (R : Type*) [CommRing R] (d : ℕ) (x y : R) : R :=
  ∑ τ : Equiv.Perm (Fin d), x ^ permDes τ * y ^ permMaj τ

/-- **The first Euler–Mahonian polynomial is $1$.** For every commutative ring $R$ and all
$x, y \in R$, the Euler–Mahonian polynomial $E_1$ satisfies $E_1(x, y) = 1$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 1 (`F_1 = 1` in recursion (1)). -/
public theorem eulerMahonian_one (R : Type*) [CommRing R] (x y : R) :
    eulerMahonian R 1 x y = 1 := by
  simp [eulerMahonian, permDes, permMaj, permDescentSet]

/-- **Euler–Mahonian polynomial $E_3$ at $(2, 3)$.** Over the integers, the Euler–Mahonian
polynomial $E_3$ takes the value $E_3(2, 3) = 157$.

This agrees with $E_3(x, y) = 1 + 2xy + 2xy^2 + x^2y^3$: the six permutations of $S_3$ have
$(\operatorname{des}, \operatorname{maj})$ equal to $(0, 0)$, $(1, 1)$, $(1, 1)$, $(1, 2)$,
$(1, 2)$ and $(2, 3)$. Only the value at $x = 2$, $y = 3$ is checked, not the polynomial
identity.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 1. -/
public theorem eulerMahonian_three_two_three : eulerMahonian ℤ 3 2 3 = 157 := by decide

/-- **Permutations of $S_3$ with descent set $\{1\}$.** Exactly two permutations $\tau \in S_3$
have exactly one descent and major index $1$, that is, $\operatorname{des}(\tau) = 1$ and
$\operatorname{maj}(\tau) = 1$; equivalently, their descent set is $\{1\}$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 1. -/
public theorem card_perm_three_des_one_maj_one :
    ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter
      fun τ => permDes τ = 1 ∧ permMaj τ = 1).card = 2 := by decide

namespace eulerMahonian_succ_recursion

open Equiv.Perm

variable {n : ℕ}

/-- Insert zero at position `i` and increment each old letter. -/
private noncomputable def insertMin (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :=
  (decomposeFin'Symm i τ.symm).symm

private theorem value_at_slot (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    permValueAt (insertMin i τ) i = 0 := by
  simp [permValueAt, insertMin]

private theorem value_before (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1)))
    (j : ℕ) (hj : j < i) : permValueAt (insertMin i τ) j = permValueAt τ j + 1 := by
  have hj' : j < n + 1 := by omega
  let a : Fin (n + 1) := ⟨j, hj'⟩
  have h : (insertMin i τ) (i.succAbove a) = (τ a).succ := by
    simpa [insertMin] using decomposeFin'Symm_symm_succAbove i τ.symm (τ a)
  rw [Fin.succAbove_of_castSucc_lt _ _ hj] at h
  simpa [permValueAt, hj', show j < n + 2 by omega, a] using congrArg Fin.val h

private theorem value_after (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1)))
    (j : ℕ) (hij : i ≤ j) (hj : j < n + 1) :
    permValueAt (insertMin i τ) (j + 1) = permValueAt τ j + 1 := by
  let a : Fin (n + 1) := ⟨j, hj⟩
  have h : (insertMin i τ) (i.succAbove a) = (τ a).succ := by
    simpa [insertMin] using decomposeFin'Symm_symm_succAbove i τ.symm (τ a)
  rw [Fin.succAbove_of_le_castSucc _ _ hij] at h
  simpa [permValueAt, hj, show j + 1 < n + 2 by omega, a] using congrArg Fin.val h

/-- Include the initial position as a sentinel in the descent set. -/
private def breaks {d : ℕ} (τ : Equiv.Perm (Fin d)) := insert 0 (permDescentSet τ)

private theorem mem_breaks_succ {d : ℕ} (τ : Equiv.Perm (Fin d)) (j : ℕ) :
    j + 1 ∈ breaks τ ↔ j + 1 < d ∧ permValueAt τ (j + 1) < permValueAt τ j := by
  simp [breaks, permDescentSet]
  omega

private theorem zero_not_descent {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    0 ∉ permDescentSet τ := by
  simp [permDescentSet]

/-- A descent strictly after the insertion slot moves one place to the right. -/
private def shift (i : ℕ) : ℕ ↪ ℕ where
  toFun p := if i < p then p + 1 else p
  inj' := by
    intro p q h
    dsimp at h
    split at h <;> split at h <;> omega

private theorem shift_apply (i p : ℕ) : shift i p = (if i < p then p + 1 else p) := rfl

private theorem mem_shift_of_le {i p : ℕ} (h : p ≤ i) (s : Finset ℕ) :
    p ∈ s.map (shift i) ↔ p ∈ s := by
  simpa [shift_apply, h.not_gt] using (Finset.mem_map' (shift i) (s := s) (a := p))

private theorem breaks_insertMin (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    breaks (insertMin i τ) = insert i.val ((breaks τ).map (shift i)) := by
  ext p
  cases p with
  | zero => simp [breaks, shift_apply]
  | succ j =>
    rw [mem_breaks_succ, Finset.mem_insert]
    rcases lt_trichotomy (j + 1) i.val with h | h | h
    · rw [mem_shift_of_le h.le, mem_breaks_succ, value_before i τ _ h,
        value_before i τ j (by omega)]
      omega
    · rw [h, value_at_slot, value_before i τ j (by omega)]
      simp [i.isLt]
    · rw [or_iff_right (by omega : j + 1 ≠ i.val)]
      rcases eq_or_lt_of_le (show i.val ≤ j by omega) with he | he
      · subst j
        have hgap : i.val + 1 ∉ (breaks τ).map (shift i.val) := by
          rintro hj
          obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj
          rw [shift_apply] at hk
          split at hk <;> omega
        simp only [hgap, iff_false, not_and]
        intro hi
        rw [value_after i τ _ le_rfl (by omega), value_at_slot]
        omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        have hmap := Finset.mem_map' (shift i.val) (s := breaks τ) (a := k + 1)
        rw [shift_apply, ite_eq_left he] at hmap
        rw [hmap, mem_breaks_succ]
        by_cases hk : k + 1 < n + 1
        · rw [value_after i τ _ he.le hk, value_after i τ k (by omega) (by omega)]
          simp only [Nat.succ_eq_add_one, Nat.add_lt_add_iff_right]
        · omega

private def rightCount (s : Finset ℕ) (i : ℕ) := (s.filter (i < ·)).card

private theorem card_breaks {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    (breaks τ).card = permDes τ + 1 := by
  simp [breaks, permDes, zero_not_descent]

private theorem sum_breaks {d : ℕ} (τ : Equiv.Perm (Fin d)) :
    ∑ p ∈ breaks τ, p = permMaj τ := by
  simp [breaks, permMaj, zero_not_descent]

private theorem des_insertMin (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    permDes (insertMin i τ) = permDes τ + (if i.val ∈ breaks τ then 0 else 1) := by
  have h := congrArg Finset.card (breaks_insertMin i τ)
  by_cases hi : i.val ∈ breaks τ
  · simpa [card_breaks, Finset.insert_eq_of_mem ((mem_shift_of_le le_rfl _).mpr hi), hi] using h
  · have hi' := (mem_shift_of_le le_rfl _).not.mpr hi
    simpa [Finset.card_insert_of_notMem hi', card_breaks, hi] using h

private theorem maj_insertMin (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    permMaj (insertMin i τ) = permMaj τ + rightCount (breaks τ) i +
      (if i.val ∈ breaks τ then 0 else i.val) := by
  have hs : ∑ p ∈ (breaks τ).map (shift i.val), p = permMaj τ + rightCount (breaks τ) i := by
    simp only [Finset.sum_map, shift_apply]
    simp_rw [show ∀ p : ℕ, (if i.val < p then p + 1 else p) =
        p + (if i.val < p then 1 else 0) from fun p => by split <;> simp_all]
    simp [Finset.sum_add_distrib, sum_breaks, rightCount, Finset.sum_boole]
  rw [← sum_breaks, breaks_insertMin]
  by_cases hi : i.val ∈ breaks τ
  · simp [Finset.insert_eq_of_mem ((mem_shift_of_le le_rfl _).mpr hi), hs, hi]
  · have hi' := (mem_shift_of_le le_rfl _).not.mpr hi
    simp [Finset.sum_insert hi', hs, hi, add_comm]

private theorem rightCount_step (s : Finset ℕ) (i : ℕ) :
    rightCount s i = rightCount s (i + 1) + (if i + 1 ∈ s then 1 else 0) := by
  unfold rightCount
  by_cases h : i + 1 ∈ s
  · have he : s.filter (i < ·) = insert (i + 1) (s.filter (i + 1 < ·)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      grind
    simp [he, h]
  · have he : s.filter (i < ·) = s.filter (i + 1 < ·) := by
      apply Finset.filter_congr
      grind
    simp [he, h]

variable {R : Type*} [CommRing R]

/-- The factor gained by inserting at `i`, after removing the weight of the old permutation. -/
private def slotWeight (s : Finset ℕ) (x y : R) (i : ℕ) : R :=
  if i ∈ s then y ^ rightCount s i else x * y ^ (i + rightCount s i)

private theorem weight_insertMin (i : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) (x y : R) :
    x ^ permDes (insertMin i τ) * y ^ permMaj (insertMin i τ) =
      (x ^ permDes τ * y ^ permMaj τ) * slotWeight (breaks τ) x y i := by
  rw [des_insertMin, maj_insertMin]
  by_cases hi : i.val ∈ breaks τ <;> simp [slotWeight, hi, pow_add] <;> ring

/-- As the slot moves right, descent slots and the other slots each telescope. -/
private theorem sum_slotWeight (s : Finset ℕ) (h₀ : 0 ∈ s) (x y : R) (m : ℕ) :
    (1 - y) * ∑ i ∈ Finset.range (m + 1), slotWeight s x y i =
      y ^ rightCount s m - y ^ (rightCount s 0 + 1) +
        x * (y ^ (rightCount s 0 + 1) - y ^ (m + rightCount s m + 1)) := by
  induction m with
  | zero => simp [slotWeight, h₀, pow_succ, sub_mul, mul_comm]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h := rightCount_step s m
    by_cases hm : m + 1 ∈ s <;> simp [hm] at h <;>
      simp only [slotWeight, hm, h, ↓reduceIte, pow_add, pow_one] <;> ring

private theorem sum_insertMin (τ : Equiv.Perm (Fin (n + 1))) (x y : R) :
    (1 - y) * ∑ i : Fin (n + 2), x ^ permDes (insertMin i τ) * y ^ permMaj (insertMin i τ) =
      (1 - x * y ^ (n + 2)) * (x ^ permDes τ * y ^ permMaj τ) -
        y * (1 - x) * ((x * y) ^ permDes τ * y ^ permMaj τ) := by
  have h₀ : rightCount (breaks τ) 0 = permDes τ := by
    unfold rightCount breaks
    rw [Finset.filter_insert]
    simp only [lt_irrefl, ↓reduceIte]
    rw [Finset.filter_true_of_mem]
    · rfl
    · exact fun p hp => Nat.pos_of_ne_zero (fun he => zero_not_descent τ (he ▸ hp))
  have hn : rightCount (breaks τ) (n + 1) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro p hp
    cases p with
    | zero => omega
    | succ j =>
      have := ((mem_breaks_succ ..).mp hp).1
      omega
  simp_rw [weight_insertMin]
  rw [← Finset.mul_sum, mul_left_comm, Fin.sum_univ_eq_sum_range,
    sum_slotWeight (breaks τ) (Finset.mem_insert_self ..), h₀, hn]
  simp only [pow_zero, add_zero, pow_succ, mul_pow]
  ring

private theorem eulerMahonian_eq_sum_insertMin (n : ℕ) (x y : R) :
    eulerMahonian R (n + 2) x y = ∑ τ : Equiv.Perm (Fin (n + 1)), ∑ i : Fin (n + 2),
      x ^ permDes (insertMin i τ) * y ^ permMaj (insertMin i τ) := by
  let e : Fin (n + 2) × Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 2)) :=
    ((Equiv.refl _).prodCongr (Equiv.symmEquiv _ _)).trans
      (decomposeFin'.symm.trans (Equiv.symmEquiv _ _))
  rw [eulerMahonian, ← e.sum_comp, Fintype.sum_prod_type_right]
  rfl

end eulerMahonian_succ_recursion

open eulerMahonian_succ_recursion in
/-- **Recursion for the Euler–Mahonian polynomials.** For every commutative ring $R$, every
natural number $d \ge 1$ and all $x, y \in R$, the Euler–Mahonian polynomials $E_d$ and
$E_{d+1}$ satisfy

$$(1 - y) E_{d+1}(x, y) = (1 - x y^{d+1}) E_d(x, y) - y (1 - x) E_d(xy, y).$$

Together with $E_1 = 1$, this says that the Euler–Mahonian polynomials are the
Dockery–Jameson–Sellers–Wilson polynomials $F_d$, defined by $F_1 = 1$ and
$F_d(q_0, w) = \bigl((1 - q_0 w^d) F_{d-1}(q_0, w) - w (1 - q_0) F_{d-1}(q_0 w, w)\bigr)/(1 - w)$
for $d \ge 2$: since $1 - w$ is a nonzerodivisor in $\mathbb{Z}[q_0, w]$, the recursion is
stated multiplied by $1 - w$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Theorem 1 (`integers-2026-A13-thm-1`) with
recursion (1). -/
public theorem eulerMahonian_succ_recursion (R : Type*) [CommRing R] (d : ℕ)
    (hd : 1 ≤ d) (x y : R) :
    (1 - y) * eulerMahonian R (d + 1) x y =
      (1 - x * y ^ (d + 1)) * eulerMahonian R d x y -
        y * (1 - x) * eulerMahonian R d (x * y) y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [eulerMahonian_eq_sum_insertMin, Finset.mul_sum]
  simp_rw [sum_insertMin]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

/-- **Position of the $k$th link of a multifold partition diamond.** For natural numbers
$d_1, \dots, d_M$ (the numbers of folds of the $M$ diamonds) and a natural number $k$, the
position of the $k$th link, counting positions from $0$, is
$L_k = \sum_{m=1}^{\min(k, M)} (d_m + 1)$. In particular $L_0 = 0$, and
$L_k = d_1 + \dots + d_M + M$ for every $k \ge M$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Figure 3 and Section 3. -/
public def diamondLinkPos (ds : List ℕ) (k : ℕ) : ℕ := ((ds.take k).map (· + 1)).sum

/-- **Number of parts of a multifold partition diamond.** The multifold partition diamond whose
$M$ diamonds have $d_1, \dots, d_M$ folds has $c = d_1 + \dots + d_M + M + 1$ parts.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Figure 3 (`c = M(d + 1) + 1`). -/
public def diamondSize (ds : List ℕ) : ℕ := diamondLinkPos ds ds.length + 1

/-- **The set of link positions of a multifold partition diamond.** For natural numbers
$d_1, \dots, d_M$, the set of link positions is $\{L_0, L_1, \dots, L_M\}$, where
$L_k = \sum_{m=1}^{k} (d_m + 1)$ is the position of the $k$th link. These positions satisfy
$0 = L_0 < L_1 < \dots < L_M = c - 1$, where $c = d_1 + \dots + d_M + M + 1$ is the number of
parts.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Figure 3. -/
public def diamondLinks (ds : List ℕ) : Finset ℕ :=
  (Finset.range (ds.length + 1)).image (diamondLinkPos ds)

/-- **Multifold partition diamonds with given fold and link sums.** Let $d_1, \dots, d_M$ be
natural numbers, let $L_k = \sum_{m=1}^{k} (d_m + 1)$ for $0 \le k \le M$ be the link
positions, let $c = L_M + 1$, and let $i$ and $j$ be natural numbers. A function
$b : \mathbb{N} \to \mathbb{N}$ is a multifold partition diamond with fold sum $i$ and link sum
$j$ when the following hold: for every $k$ with $0 \le k < M$ and every $f$ with
$1 \le f \le d_{k+1}$, we have $b(L_k) \le b(L_k + f) \le b(L_{k+1})$; the sum of $b(p)$ over
the positions $p < c$ different from $L_0, \dots, L_M$ is $i$; and
$b(L_0) + \dots + b(L_M) = j$.

This models the paper's $P$-partitions (order-preserving maps to $\mathbb{Z}_{\ge 0}$) of the
poset in which, for each $k < M$, the folds at positions $L_k + 1, \dots, L_k + d_{k+1}$ lie
above the link at $L_k$ and below the link at $L_{k+1}$. In particular, when every
$d_k \ge 1$, $b(0)$ is the smallest of $b(0), \dots, b(c - 1)$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Sections 2-3. -/
public def IsMultifoldDiamond (ds : List ℕ) (i j : ℕ) (b : ℕ → ℕ) : Prop :=
  (∀ k ∈ Finset.range ds.length, ∀ f ∈ Finset.Icc 1 (ds.getD k 0),
      b (diamondLinkPos ds k) ≤ b (diamondLinkPos ds k + f) ∧
        b (diamondLinkPos ds k + f) ≤ b (diamondLinkPos ds (k + 1))) ∧
    (∑ p ∈ (Finset.range (diamondSize ds)).filter (· ∉ diamondLinks ds), b p) = i ∧
    (∑ p ∈ diamondLinks ds, b p) = j

/-- Decidability of `IsMultifoldDiamond`.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Sections 2-3. -/
public instance (ds : List ℕ) (i j : ℕ) : DecidablePred (IsMultifoldDiamond ds i j) :=
  fun b => by unfold IsMultifoldDiamond; infer_instance

/-- **Extending a part vector by zero.** Let $c = d_1 + \dots + d_M + M + 1$ be the number of
parts of the multifold partition diamond whose diamonds have $d_1, \dots, d_M$ folds, and let
$n$ be a natural number. A vector $(a_0, \dots, a_{c-1})$ with entries in $\{0, \dots, n - 1\}$
is read as the function $\mathbb{N} \to \mathbb{N}$ that sends $p$ to $a_p$ for $p < c$ and to
$0$ for $p \ge c$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Section 2. -/
public def diamondPart {ds : List ℕ} {n : ℕ} (a : Fin (diamondSize ds) → Fin n) (p : ℕ) : ℕ :=
  if h : p < diamondSize ds then (a ⟨p, h⟩ : ℕ) else 0

/-- **Number of multifold partition diamonds.** Let $d_1, \dots, d_M$ be natural numbers. Put
$L_k = \sum_{m=1}^{k} (d_m + 1)$ for $0 \le k \le M$ and $c = L_M + 1$. A multifold partition
diamond of shape $(d_1, \dots, d_M)$ is a sequence $(b_0, \dots, b_{c-1})$ of nonnegative integers
such that $b_{L_{k-1}} \le b_{L_{k-1} + f} \le b_{L_k}$ for all $1 \le k \le M$ and
$1 \le f \le d_k$. The parts $b_{L_0}, \dots, b_{L_M}$ are its links and the other parts are its
folds; its link sum is $\sum_{k=0}^{M} b_{L_k}$ and its fold sum is the sum of its folds. This is
the number of multifold partition diamonds of shape $(d_1, \dots, d_M)$ with fold sum $i$ and
link sum $j$.

Every part of such a diamond is at most $i + j$, so this number is finite.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, equation (2) and Section 3. -/
public def multifoldDiamondCount (ds : List ℕ) (i j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (diamondSize ds) → Fin (i + j + 1))).filter fun a =>
    IsMultifoldDiamond ds i j (diamondPart a)).card

/-- **Single-fold diamonds with fold sum 1 and link sum 1.** There is exactly one multifold
partition diamond of shape $(1)$ with fold sum $1$ and link sum $1$. Equivalently, there is exactly
one triple of nonnegative integers $b_0 \le b_1 \le b_2$ with $b_1 = 1$ and $b_0 + b_2 = 1$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, equation (2). -/
public theorem multifoldDiamondCount_one_one_one : multifoldDiamondCount [1] 1 1 = 1 := by
  decide

/-- **Two-fold diamonds with fold sum 1 and link sum 2.** There are exactly two multifold
partition diamonds of shape $(2)$ with fold sum $1$ and link sum $2$. Equivalently, there are
exactly two quadruples $(b_0, b_1, b_2, b_3)$ of nonnegative integers with $b_0 \le b_f \le b_3$
for $f = 1, 2$, $b_1 + b_2 = 1$ and $b_0 + b_3 = 2$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, equation (2). -/
public theorem multifoldDiamondCount_two_one_two : multifoldDiamondCount [2] 1 2 = 2 := by
  decide

/-- **The bivariate series of multifold partition diamonds.** For natural numbers
$d_1, \dots, d_M$, $\sigma_{d_1, \dots, d_M}(a, b)$ is the formal power series in
$\mathbb{Z}[[a, b]]$ whose coefficient of $a^i b^j$ is the number of multifold partition diamonds
of shape $(d_1, \dots, d_M)$ with fold sum $i$ and link sum $j$. That is,
$\sigma_{d_1, \dots, d_M}(a, b) = \sum a^{\text{fold sum}} b^{\text{link sum}}$, summed over all
such diamonds. We write $\sigma_{d,M}$ for the case $d_1 = \dots = d_M = d$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, equation (2) and Section 3. -/
public def multifoldDiamondSeries (ds : List ℕ) : MvPowerSeries (Fin 2) ℤ :=
  fun e => (multifoldDiamondCount ds (e 0) (e 1) : ℤ)


section WeightEnum

open scoped MvPowerSeries.WithPiTopology

private abbrev Weight := Fin 2 →₀ ℕ
private abbrev WeightSeries := MvPowerSeries (Fin 2) ℤ

/-- Each given bidegree is attained finitely often. -/
private def FiniteWeightFibers {α : Type*} (w : α → Weight) : Prop :=
  ∀ e, Finite {x // w x = e}

/-- The coefficientwise sum of the monomials contributed by the weighted objects. -/
private noncomputable def weightEnum {α : Type*} (w : α → Weight) : WeightSeries :=
  ∑' x, MvPowerSeries.monomial (w x) (1 : ℤ)

private theorem hasSum_weightEnum {α : Type*} (w : α → Weight) (hw : FiniteWeightFibers w) :
    HasSum (fun x ↦ MvPowerSeries.monomial (w x) (1 : ℤ))
      (fun e ↦ (Nat.card {x // w x = e} : ℤ) : WeightSeries) := by
  classical
  refine MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mpr fun e ↦ ?_
  change HasSum (fun x ↦ MvPowerSeries.coeff e (MvPowerSeries.monomial (w x) (1 : ℤ)))
    (Nat.card {x // w x = e} : ℤ)
  let _ := hw e
  let _ := Fintype.ofFinite {x // w x = e}
  have h : HasSum (fun _ : {x // w x = e} ↦ (1 : ℤ)) (Nat.card {x // w x = e} : ℤ) := by
    rw [Nat.card_eq_fintype_card]
    simpa using (hasSum_fintype (fun _ : {x // w x = e} ↦ (1 : ℤ)))
  apply ((hasSum_subtype_iff_indicator (s := {x | w x = e}) (f := fun _ ↦ (1 : ℤ))).mp h).congr_fun
  intro x
  simp [Set.indicator_apply, MvPowerSeries.coeff_monomial, eq_comm]

private theorem summable_weightEnum {α : Type*} (w : α → Weight) (hw : FiniteWeightFibers w) :
    Summable (fun x ↦ MvPowerSeries.monomial (w x) (1 : ℤ)) :=
  (hasSum_weightEnum w hw).summable

private theorem coeff_weightEnum {α : Type*} (w : α → Weight) (hw : FiniteWeightFibers w)
    (e : Weight) : MvPowerSeries.coeff e (weightEnum w) = (Nat.card {x // w x = e} : ℤ) := by
  rw [weightEnum, (hasSum_weightEnum w hw).tsum_eq]
  rfl

private theorem weightEnum_equiv {α β : Type*} (E : α ≃ β) {w : α → Weight} {v : β → Weight}
    (hw : ∀ x, w x = v (E x)) : weightEnum w = weightEnum v := by
  simp only [weightEnum, hw]
  exact E.tsum_eq (fun x ↦ MvPowerSeries.monomial (v x) (1 : ℤ))

private theorem weightEnum_fintype {α : Type*} [Fintype α] (w : α → Weight) :
    weightEnum w = ∑ x, MvPowerSeries.monomial (w x) (1 : ℤ) :=
  tsum_fintype (fun x ↦ MvPowerSeries.monomial (w x) (1 : ℤ))

private theorem finiteWeightFibers_le {α : Type*} {w : α → Weight} (hw : FiniteWeightFibers w)
    (e : Weight) : Finite {x // w x ≤ e} := by
  classical
  let _ : Finite {d : Weight // d ≤ e} := (Set.finite_Iic e).to_subtype
  let _ (d : {d : Weight // d ≤ e}) : Finite {x // w x = d.val} := hw d.val
  exact Finite.of_injective
    (fun x : {x // w x ≤ e} ↦
      (⟨⟨w x.val, x.property⟩, ⟨x.val, rfl⟩⟩ : Σ d : {d : Weight // d ≤ e}, {x // w x = d.val}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.2.val) h))

private theorem finiteWeightFibers_prod {α β : Type*} (w : α → Weight) (v : β → Weight)
    (hw : FiniteWeightFibers w) (hv : FiniteWeightFibers v) :
    FiniteWeightFibers (fun p : α × β ↦ w p.1 + v p.2) := by
  intro e
  let _ := finiteWeightFibers_le hw e
  let _ := finiteWeightFibers_le hv e
  exact Finite.of_injective
    (fun p : {p : α × β // w p.1 + v p.2 = e} ↦
      ((⟨p.val.1, (le_add_of_nonneg_right zero_le).trans_eq p.property⟩,
        ⟨p.val.2, (le_add_of_nonneg_left zero_le).trans_eq p.property⟩) :
        {a // w a ≤ e} × {b // v b ≤ e}))
    (fun p q h ↦ Subtype.ext (congrArg (fun z ↦ (z.1.val, z.2.val)) h))

private theorem weightEnum_prod {α β : Type*} (w : α → Weight) (v : β → Weight)
    (hw : FiniteWeightFibers w) (hv : FiniteWeightFibers v) :
    weightEnum (fun p : α × β ↦ w p.1 + v p.2) = weightEnum w * weightEnum v := by
  have h := summable_weightEnum _ (finiteWeightFibers_prod w v hw hv)
  have hmul (p : α × β) :
      MvPowerSeries.monomial (w p.1) (1 : ℤ) * MvPowerSeries.monomial (v p.2) (1 : ℤ) =
        MvPowerSeries.monomial (w p.1 + v p.2) (1 : ℤ) := by
    rw [MvPowerSeries.monomial_mul_monomial, one_mul]
  have hprod : Summable (fun p : α × β ↦
      MvPowerSeries.monomial (w p.1) (1 : ℤ) * MvPowerSeries.monomial (v p.2) (1 : ℤ)) := by
    simpa only [hmul] using h
  simpa only [weightEnum, hmul] using
    ((summable_weightEnum w hw).tsum_mul_tsum (summable_weightEnum v hv) hprod).symm

private theorem finiteWeightFibers_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    (w : ∀ i, α i → Weight) (hw : ∀ i, FiniteWeightFibers (w i)) :
    FiniteWeightFibers (fun x : ∀ i, α i ↦ ∑ i, w i (x i)) := by
  classical
  intro e
  let _ (i : ι) := finiteWeightFibers_le (hw i) e
  exact Finite.of_injective
    (fun x : {x : ∀ i, α i // ∑ i, w i (x i) = e} ↦ fun i ↦
      (⟨x.val i, (Finset.single_le_sum (f := fun j ↦ w j (x.val j))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_eq x.property⟩ : {a // w i a ≤ e}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z i ↦ (z i).val) h))

universe u in
private theorem weightEnum_pi {ι : Type*} [Fintype ι] {α : ι → Type u}
    (w : ∀ i, α i → Weight) (hw : ∀ i, FiniteWeightFibers (w i)) :
    weightEnum (fun x : ∀ i, α i ↦ ∑ i, w i (x i)) = ∏ i, weightEnum (w i) := by
  classical
  refine Fintype.induction_empty_option (P := fun ι _ ↦
    ∀ (α : ι → Type u) (w : ∀ i, α i → Weight),
      (∀ i, FiniteWeightFibers (w i)) →
        weightEnum (fun x : ∀ i, α i ↦ ∑ i, w i (x i)) = ∏ i, weightEnum (w i))
    ?_ ?_ ?_ ι α w hw
  · intro ι κ _ E ih α w hw
    let _ := Fintype.ofEquiv κ E.symm
    have he (x : ∀ i, α (E i)) :
        (∑ i, w (E i) (x i)) = ∑ k, w k ((Equiv.piCongrLeft α E) x k) := by
      rw [← E.sum_comp]
      simp
    rw [← weightEnum_equiv (Equiv.piCongrLeft α E) he,
      ih _ (fun i ↦ w (E i)) (fun i ↦ hw (E i))]
    exact E.prod_comp (fun k ↦ weightEnum (w k))
  · intro α w hw
    let _ : Unique (∀ i, α i) :=
      ⟨⟨fun i ↦ PEmpty.elim i⟩, fun x ↦ funext fun i ↦ PEmpty.elim i⟩
    simp [weightEnum_fintype, MvPowerSeries.monomial_zero_one]
  · intro ι _ ih α w hw
    rw [← weightEnum_equiv Equiv.piOptionEquivProd.symm
      (w := fun p : α none × (∀ i : ι, α (some i)) ↦ w none p.1 + ∑ i, w (some i) (p.2 i))
      (by intro p; simp [Fintype.sum_option])]
    rw [weightEnum_prod _ _ (hw none) (finiteWeightFibers_pi _ (fun i ↦ hw (some i))),
      ih _ (fun i ↦ w (some i)) (fun i ↦ hw (some i)), Fintype.prod_option]

private theorem finiteWeightFibers_nsmul (e : Weight) (he : 0 < e 1) :
    FiniteWeightFibers (fun n : ℕ ↦ n • e) := by
  intro d
  have hinj : Function.Injective (fun n : ℕ ↦ n • e) := by
    intro a b h
    apply Nat.eq_of_mul_eq_mul_right he
    simpa [Finsupp.nsmul_apply, nsmul_eq_mul] using congrArg (fun v : Weight ↦ v 1) h
  exact Finite.of_injective (fun _ : {n : ℕ // n • e = d} ↦ ())
    (fun a b _ ↦ Subtype.ext (hinj (a.property.trans b.property.symm)))

private theorem one_sub_monomial_mul_weightEnum_nsmul (e : Weight) (he : 0 < e 1) :
    (1 - MvPowerSeries.monomial e (1 : ℤ)) * weightEnum (fun n : ℕ ↦ n • e) = 1 := by
  have hne : (0 : Weight) ≠ e := by
    intro h
    simp [← h] at he
  have hc : MvPowerSeries.constantCoeff (MvPowerSeries.monomial e (1 : ℤ)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_monomial_ne hne]
  simpa only [weightEnum, MvPowerSeries.monomial_pow, one_pow] using
    MvPowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc

private theorem monomial_eq_X_pow_mul (e : Weight) :
    MvPowerSeries.monomial e (1 : ℤ) =
      (MvPowerSeries.X (0 : Fin 2) : WeightSeries) ^ e 0 * MvPowerSeries.X 1 ^ e 1 := by
  classical
  rw [MvPowerSeries.monomial_one_eq, Finsupp.prod_of_support_subset e (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]

end WeightEnum

/-- A block normalized so that its lower link is zero. -/
private abbrev LocalBlock (d : ℕ) := {p : ℕ × (Fin d → ℕ) // ∀ i, p.2 i ≤ p.1}

private theorem block_descent_bounds {d : ℕ} {τ : Equiv.Perm (Fin d)} {j : ℕ}
    (hj : j ∈ permDescentSet τ) : 0 < j ∧ j < d := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
  have h := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  change 0 < k + 1 ∧ k + 1 < d
  omega

private theorem block_mem_descent_step {d : ℕ} (τ : Equiv.Perm (Fin d)) (k : ℕ)
    (hk : k + 1 < d) :
    k + 1 ∈ permDescentSet τ ↔ τ ⟨k + 1, hk⟩ < τ ⟨k, by omega⟩ := by
  have hk' : k < d := by omega
  simp [permDescentSet]
  simp [permValueAt, hk, hk', show k < d - 1 by omega]

/-- A descent receives one unit of extra gap to force the adjacent values to differ. -/
private def blockBump {d : ℕ} (τ : Equiv.Perm (Fin d)) (j : ℕ) : ℕ :=
  if j ∈ permDescentSet τ then 1 else 0

/-- Heights in sorted order, starting at the upper link and ending at zero. -/
private def blockLevel {d : ℕ} (p : LocalBlock d) (τ : Equiv.Perm (Fin d)) : ℕ → ℕ
  | 0 => p.1.1
  | k + 1 => if h : k < d then p.1.2 (τ ⟨k, h⟩) else 0

private theorem block_level_step {d : ℕ} (p : LocalBlock d) (τ : Equiv.Perm (Fin d))
    (hτ : Antitone (p.1.2 ∘ τ)) (j : ℕ) : blockLevel p τ (j + 1) ≤ blockLevel p τ j := by
  cases j with
  | zero =>
    by_cases h : 0 < d
    · simpa [blockLevel, h] using p.2 (τ ⟨0, h⟩)
    · simp [blockLevel, h]
  | succ k =>
    by_cases h : k + 1 < d
    · have hk : k < d := by omega
      simpa [blockLevel, h, hk] using
        hτ (show (⟨k, hk⟩ : Fin d) ≤ ⟨k + 1, h⟩ from Nat.le_succ k)
    · simp [blockLevel, h]

private def blockRaw {d : ℕ} (p : LocalBlock d) (τ : Equiv.Perm (Fin d)) (j : Fin (d + 1)) : ℕ :=
  blockLevel p τ j.val - blockLevel p τ (j.val + 1)

private theorem block_bump_le_raw {d : ℕ} (p : LocalBlock d) (j : Fin (d + 1)) :
    let τ := Tuple.sortDesc p.1.2
    blockBump τ j.val ≤ blockRaw p τ j := by
  let τ := Tuple.sortDesc p.1.2
  change blockBump τ j.val ≤ blockRaw p τ j
  obtain ⟨j, hj⟩ := j
  by_cases h : j ∈ permDescentSet τ
  · have hb := block_descent_bounds h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb.1)
    have hk : k < d := by omega
    have hdesc := (block_mem_descent_step τ k hb.2).mp h
    obtain ⟨ha, hs⟩ := Tuple.eq_sortDesc_iff.mp (show τ = Tuple.sortDesc p.1.2 from rfl)
    have hkk : (⟨k, hk⟩ : Fin d) ≤ ⟨k + 1, hb.2⟩ := Nat.le_succ k
    have hlt : p.1.2 (τ ⟨k + 1, hb.2⟩) < p.1.2 (τ ⟨k, hk⟩) :=
      lt_of_le_of_ne (ha hkk) fun he => (not_le_of_gt hdesc) (hs hkk he.symm)
    simp only [blockBump, h, ↓reduceIte, blockRaw, blockLevel, hk, hb.2, ↓reduceDIte,
      Nat.succ_eq_add_one]
    omega
  · simp [blockBump, h]

/-- The height at rank `k` is the sum of the gaps with index at least `k`. -/
private def blockSuffix {d : ℕ} (r : Fin (d + 1) → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => k ≤ j.val), r j

private theorem block_suffix_anti {d : ℕ} (r : Fin (d + 1) → ℕ) : Antitone (blockSuffix r) := by
  intro k l h
  apply Finset.sum_le_sum_of_subset
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hj).2⟩

private theorem block_suffix_zero {d : ℕ} (r : Fin (d + 1) → ℕ) : blockSuffix r 0 = ∑ j, r j := by
  simp [blockSuffix]

private theorem block_suffix_end {d : ℕ} (r : Fin (d + 1) → ℕ) (k : ℕ) (hk : d < k) :
    blockSuffix r k = 0 := by
  unfold blockSuffix
  rw [Finset.filter_false_of_mem]
  · simp
  · intro j _
    have := j.isLt
    omega

private theorem block_suffix_step {d : ℕ} (r : Fin (d + 1) → ℕ) (j : Fin (d + 1)) :
    blockSuffix r j.val = blockSuffix r (j.val + 1) + r j := by
  have h : Finset.univ.filter (fun i : Fin (d + 1) => j.val ≤ i.val) =
      insert j (Finset.univ.filter (fun i => j.val + 1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [← Fin.val_inj]
    omega
  unfold blockSuffix
  rw [h, Finset.sum_insert]
  · exact Nat.add_comm _ _
  · simp

private theorem block_suffix_raw {d : ℕ} (p : LocalBlock d) (τ : Equiv.Perm (Fin d))
    (hτ : Antitone (p.1.2 ∘ τ)) (k : ℕ) (hk : k ≤ d + 1) :
    blockSuffix (blockRaw p τ) k = blockLevel p τ k := by
  refine Nat.decreasingInduction
    (motive := fun k _ => blockSuffix (blockRaw p τ) k = blockLevel p τ k) ?_ ?_ hk
  · intro j hj ih
    rw [block_suffix_step (j := ⟨j, hj⟩), ih]
    exact Nat.add_sub_of_le (block_level_step p τ hτ j)
  · simp [block_suffix_end, blockLevel]

private def blockPadded {d : ℕ} (τ : Equiv.Perm (Fin d)) (g : Fin (d + 1) → ℕ)
    (j : Fin (d + 1)) : ℕ :=
  blockBump τ j.val + g j

private def blockRebuild {d : ℕ} (τ : Equiv.Perm (Fin d)) (g : Fin (d + 1) → ℕ) : LocalBlock d :=
  let r := blockPadded τ g
  ⟨(blockSuffix r 0, fun i => blockSuffix r ((τ.symm i).val + 1)),
    fun _ => block_suffix_anti r (Nat.zero_le _)⟩

private theorem block_level_rebuild {d : ℕ} (τ : Equiv.Perm (Fin d)) (g : Fin (d + 1) → ℕ)
    (k : ℕ) : blockLevel (blockRebuild τ g) τ k = blockSuffix (blockPadded τ g) k := by
  cases k with
  | zero => rfl
  | succ k =>
    by_cases h : k < d
    · simp [blockLevel, blockRebuild, h]
    · rw [block_suffix_end _ _ (by omega)]
      simp [blockLevel, h]

private theorem block_sort_rebuild {d : ℕ} (τ : Equiv.Perm (Fin d)) (g : Fin (d + 1) → ℕ) :
    Tuple.sortDesc (blockRebuild τ g).1.2 = τ := by
  symm
  apply Tuple.eq_sortDesc_iff.mpr
  let r := blockPadded τ g
  have hv (i : Fin d) : (blockRebuild τ g).1.2 (τ i) = blockSuffix r (i.val + 1) := by
    simp [blockRebuild, r]
  refine ⟨?_, ?_⟩
  · intro i j hij
    simpa only [Function.comp_apply, hv] using
      block_suffix_anti r (Nat.succ_le_succ (show i.val ≤ j.val from hij))
  · intro i j hij he
    change (blockRebuild τ g).1.2 (τ i) = (blockRebuild τ g).1.2 (τ j) at he
    rw [hv, hv] at he
    let key (i : Fin d) : (OrderDual ℕ) ×ₗ Fin d :=
      toLex (OrderDual.toDual (blockSuffix r (i.val + 1)), τ i)
    have hm : Monotone key := by
      cases d with
      | zero => exact fun {i} => i.elim0
      | succ n =>
        apply Fin.monotone_iff_le_succ.mpr
        intro k
        have hk : k.val + 1 < n + 1 := Nat.succ_lt_succ k.isLt
        have hstep := block_suffix_step r ⟨k.val + 1, by omega⟩
        change toLex (OrderDual.toDual (blockSuffix r (k.val + 1)), τ k.castSucc) ≤
          toLex (OrderDual.toDual (blockSuffix r (k.val + 2)), τ k.succ)
        rw [Prod.Lex.toLex_le_toLex]
        change blockSuffix r (k.val + 2) < blockSuffix r (k.val + 1) ∨
          blockSuffix r (k.val + 1) = blockSuffix r (k.val + 2) ∧ τ k.castSucc ≤ τ k.succ
        by_cases h : τ k.succ < τ k.castSucc
        · left
          have hd := (block_mem_descent_step τ k.val hk).mpr h
          change blockSuffix r (k.val + 1) = blockSuffix r (k.val + 2) +
            (blockBump τ (k.val + 1) + g ⟨k.val + 1, by omega⟩) at hstep
          simp only [blockBump, hd, ↓reduceIte] at hstep
          omega
        · rcases lt_or_eq_of_le (block_suffix_anti r (Nat.le_succ (k.val + 1))) with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq.symm, le_of_not_gt h⟩
    have h := Prod.Lex.toLex_le_toLex.mp (hm hij)
    change blockSuffix r (j.val + 1) < blockSuffix r (i.val + 1) ∨
      blockSuffix r (i.val + 1) = blockSuffix r (j.val + 1) ∧ τ i ≤ τ j at h
    exact (h.resolve_left he.not_gt).2

/-- Sort folds by decreasing height, breaking ties by increasing original index.
Gap `j` has `j` folds above it; remove one unit at each descent to obtain free gaps. -/
private noncomputable def blockGaps (d : ℕ) :
    LocalBlock d ≃ Equiv.Perm (Fin d) × (Fin (d + 1) → ℕ) where
  toFun p :=
    let τ := Tuple.sortDesc p.1.2
    (τ, fun j => blockRaw p τ j - blockBump τ j.val)
  invFun a := blockRebuild a.1 a.2
  left_inv p := by
    let τ := Tuple.sortDesc p.1.2
    let g (j : Fin (d + 1)) := blockRaw p τ j - blockBump τ j.val
    have hpad : blockPadded τ g = blockRaw p τ := by
      funext j
      exact Nat.add_sub_of_le (block_bump_le_raw p j)
    have hτ := Tuple.antitone_sortDesc p.1.2
    apply Subtype.ext
    apply Prod.ext
    · change blockSuffix (blockPadded τ g) 0 = p.1.1
      rw [hpad, block_suffix_raw p τ hτ 0 (Nat.zero_le _)]
      rfl
    · funext i
      change blockSuffix (blockPadded τ g) ((τ.symm i).val + 1) = p.1.2 i
      have hi := (τ.symm i).isLt
      rw [hpad, block_suffix_raw p τ hτ _ (by omega)]
      simp [blockLevel, hi]
  right_inv := by
    rintro ⟨τ, g⟩
    have hsort := block_sort_rebuild τ g
    apply Prod.ext
    · exact hsort
    · change (fun j => blockRaw (blockRebuild τ g) (Tuple.sortDesc (blockRebuild τ g).1.2) j -
          blockBump (Tuple.sortDesc (blockRebuild τ g).1.2) j.val) = g
      rw [hsort]
      funext j
      rw [blockRaw, block_level_rebuild, block_level_rebuild, block_suffix_step _ j]
      simp [blockPadded]

private theorem block_sum_bump {d : ℕ} (τ : Equiv.Perm (Fin d)) (w : ℕ → ℕ) :
    (∑ j : Fin (d + 1), w j.val * blockBump τ j.val) = ∑ j ∈ permDescentSet τ, w j := by
  have h : (Finset.univ.filter (fun j : Fin (d + 1) => j.val ∈ permDescentSet τ)).map
      Fin.valEmbedding = permDescentSet τ := by
    ext j
    constructor
    · rintro hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      have hlt := (block_descent_bounds hj).2
      exact Finset.mem_map.mpr ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  simp_rw [blockBump, mul_ite, mul_one, mul_zero]
  conv_rhs => rw [← h, Finset.sum_map, Finset.sum_filter]
  rfl

private theorem block_sum_suffix {d : ℕ} (r : Fin (d + 1) → ℕ) :
    (∑ i : Fin d, blockSuffix r (i.val + 1)) = ∑ j : Fin (d + 1), j.val * r j := by
  simp_rw [blockSuffix, Finset.sum_filter, Nat.succ_le_iff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j.val then r j else 0), ← Finset.sum_filter]
  have h : (Finset.range d).filter (· < j.val) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := j.isLt
    omega
  simp [h]

private theorem blockGaps_symm_upper {d : ℕ} (τ : Equiv.Perm (Fin d)) (g : Fin (d + 1) → ℕ) :
    let p := (blockGaps d).symm (τ, g)
    p.1.1 = permDes τ + ∑ j, g j := by
  change blockSuffix (blockPadded τ g) 0 = _
  simp only [block_suffix_zero, blockPadded, Finset.sum_add_distrib]
  have h := block_sum_bump τ (fun _ => 1)
  simpa [permDes] using congrArg (· + ∑ j, g j) h

private theorem blockGaps_symm_fold_sum {d : ℕ} (τ : Equiv.Perm (Fin d))
    (g : Fin (d + 1) → ℕ) :
    let p := (blockGaps d).symm (τ, g)
    (∑ i, p.1.2 i) = permMaj τ + ∑ j : Fin (d + 1), j.val * g j := by
  change (∑ i, blockSuffix (blockPadded τ g) ((τ.symm i).val + 1)) = _
  rw [τ.symm.sum_comp (fun i => blockSuffix (blockPadded τ g) (i.val + 1)), block_sum_suffix]
  simp only [blockPadded, Nat.mul_add, Finset.sum_add_distrib]
  simpa [permMaj] using congrArg (· + ∑ j : Fin (d + 1), j.val * g j)
    (block_sum_bump τ (fun j => j))

private noncomputable def degree (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[local simp] private theorem degree_zero (i j : ℕ) : degree i j 0 = i := by simp [degree]
@[local simp] private theorem degree_one (i j : ℕ) : degree i j 1 = j := by simp [degree]

private theorem degree_eq_iff {i j : ℕ} {e : Fin 2 →₀ ℕ} :
    degree i j = e ↔ i = e 0 ∧ j = e 1 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩
  · rintro ⟨hi, hj⟩
    ext a
    fin_cases a <;> simp [hi, hj]

-- The upper link raises all later folds by its increment. The number of those folds
-- need not equal the number of later blocks times the current block size.
private noncomputable def blockWeight (n s : ℕ) {d : ℕ} (a : LocalBlock d) : Fin 2 →₀ ℕ :=
  degree (s * a.1.1 + ∑ f, a.1.2 f) (n * a.1.1)

open MvPowerSeries

private theorem degree_nsmul (i j k : ℕ) : k • degree i j = degree (i * k) (j * k) := by
  apply Finsupp.ext
  intro c
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> decide
  rcases hc with rfl | rfl <;> simp [Finsupp.nsmul_apply, Nat.mul_comm]

private noncomputable def gapDegree (d n s : ℕ) (j : Fin (d + 1)) : Fin 2 →₀ ℕ :=
  degree (s + j.val) n

private noncomputable def permWeight (n s : ℕ) {d : ℕ} (τ : Equiv.Perm (Fin d)) : Fin 2 →₀ ℕ :=
  degree (s * permDes τ + permMaj τ) (n * permDes τ)

private theorem blockWeight_gaps {d : ℕ} (n s : ℕ) (τ : Equiv.Perm (Fin d))
    (g : Fin (d + 1) → ℕ) :
    blockWeight n s ((blockGaps d).symm (τ, g)) =
      permWeight n s τ + ∑ j : Fin (d + 1), g j • gapDegree d n s j := by
  apply Finsupp.ext
  intro c
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> decide
  rcases hc with rfl | rfl
  · simp only [blockWeight, degree_zero, blockGaps_symm_upper, blockGaps_symm_fold_sum,
      Finsupp.add_apply, permWeight, Finset.sum_apply', gapDegree, degree_nsmul]
    simp only [Nat.add_mul, Finset.sum_add_distrib, Nat.mul_add, Finset.mul_sum]
    ring
  · simp only [blockWeight, degree_one, blockGaps_symm_upper, Finsupp.add_apply, permWeight,
      Finset.sum_apply', gapDegree, degree_nsmul]
    rw [Nat.mul_add, Finset.mul_sum]

private theorem finite_blockWeight {d n s : ℕ} (hn : 0 < n) :
    FiniteWeightFibers (@blockWeight n s d) := by
  intro e
  have hH (x : {x : LocalBlock d // blockWeight n s x = e}) : x.val.1.1 ≤ e 1 := by
    have he := congrArg (fun f : Fin 2 →₀ ℕ => f 1) x.property
    rw [blockWeight, degree_one] at he
    calc x.val.1.1 ≤ n * x.val.1.1 := by simpa using Nat.mul_le_mul_right x.val.1.1 hn
         _ = e 1 := he
  apply Finite.of_injective (fun x : {x : LocalBlock d // blockWeight n s x = e} =>
    (⟨x.val.1.1, Nat.lt_succ_of_le (hH x)⟩, fun j =>
      ⟨x.val.1.2 j, Nat.lt_succ_of_le ((x.val.2 j).trans (hH x))⟩) :
      {x : LocalBlock d // blockWeight n s x = e} → Fin (e 1 + 1) × (Fin d → Fin (e 1 + 1)))
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (congrArg (fun a => a.1.val) he)
    (funext fun j => congrArg (fun a => (a.2 j).val) he)

private theorem series_of_permWeight (d n s : ℕ) :
    weightEnum (permWeight (d := d) n s) = eulerMahonian (MvPowerSeries (Fin 2) ℤ) d
      (X 0 ^ s * X 1 ^ n) (X 0) := by
  rw [weightEnum_fintype, eulerMahonian]
  apply Finset.sum_congr rfl
  intro τ _
  rw [monomial_eq_X_pow_mul]
  simp only [permWeight, degree_zero, degree_one, mul_pow, ← pow_mul, pow_add]
  ac_rfl

private theorem series_of_blockWeight (d n s : ℕ) (hn : 0 < n) :
    weightEnum (blockWeight (d := d) n s) = eulerMahonian (MvPowerSeries (Fin 2) ℤ) d
        (X 0 ^ s * X 1 ^ n) (X 0) *
      ∏ j : Fin (d + 1), weightEnum (fun k : ℕ => k • gapDegree d n s j) := by
  have he (j : Fin (d + 1)) : FiniteWeightFibers (fun k : ℕ => k • gapDegree d n s j) :=
    finiteWeightFibers_nsmul _ (by simpa [gapDegree] using hn)
  rw [← series_of_permWeight d n s, ← weightEnum_pi _ he,
    ← weightEnum_prod _ _ (fun _ => inferInstance) (finiteWeightFibers_pi _ he)]
  apply weightEnum_equiv (blockGaps d)
  intro p
  simpa using blockWeight_gaps n s ((blockGaps d) p).1 ((blockGaps d) p).2

private theorem gap_product (d n s : ℕ) :
    ∏ j : Fin (d + 1), (1 - monomial (gapDegree d n s j) (1 : ℤ)) =
      ∏ j ∈ Finset.range (d + 1), (1 - X (0 : Fin 2) ^ (s + d - j) * X 1 ^ n) := by
  apply Finset.prod_bij (fun (j : Fin (d + 1)) _ => d - j.val)
  · intro j _
    exact Finset.mem_range.mpr (by omega)
  · intro i _ j _ he
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  · intro j hj
    have h := Finset.mem_range.mp hj
    exact ⟨⟨d - j, by omega⟩, Finset.mem_univ _, by
      change d - (d - j) = j
      omega⟩
  · intro j _
    rw [monomial_eq_X_pow_mul]
    simp only [gapDegree, degree_zero, degree_one]
    rw [show s + d - (d - j.val) = s + j.val by have := j.isLt; omega]

private theorem block_cancel (d n s : ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.range (d + 1), (1 - X (0 : Fin 2) ^ (s + d - j) * X 1 ^ n)) *
      weightEnum (blockWeight (d := d) n s) = eulerMahonian (MvPowerSeries (Fin 2) ℤ) d
        (X 0 ^ s * X 1 ^ n) (X 0) := by
  rw [series_of_blockWeight d n s hn, ← gap_product d n s, mul_left_comm,
    ← Finset.prod_mul_distrib]
  have h (j : Fin (d + 1)) := one_sub_monomial_mul_weightEnum_nsmul (gapDegree d n s j)
    (by rw [gapDegree, degree_one]; exact hn)
  simp only [h, Finset.prod_const_one, mul_one]

private def foldPositions (ds : List ℕ) : Finset ℕ :=
  (Finset.range (diamondSize ds)).filter (· ∉ diamondLinks ds)

private def shiftPart (d : ℕ) : ℕ ↪ ℕ :=
  ⟨fun p => d + 1 + p, fun _ _ h => Nat.add_left_cancel h⟩

@[local simp] private theorem shiftPart_apply (d p : ℕ) : shiftPart d p = d + 1 + p := rfl

@[local simp] private theorem linkPos_zero (ds : List ℕ) : diamondLinkPos ds 0 = 0 := rfl

@[local simp] private theorem linkPos_cons_succ (d : ℕ) (ds : List ℕ) (k : ℕ) :
    diamondLinkPos (d :: ds) (k + 1) = d + 1 + diamondLinkPos ds k := rfl

private theorem diamondSize_cons (d : ℕ) (ds : List ℕ) :
    diamondSize (d :: ds) = d + 1 + diamondSize ds := by
  simp only [diamondSize, List.length_cons, linkPos_cons_succ, Nat.add_assoc]

private theorem diamondLinks_cons (d : ℕ) (ds : List ℕ) :
    diamondLinks (d :: ds) = insert 0 ((diamondLinks ds).map (shiftPart d)) := by
  ext p
  simp only [diamondLinks, Finset.mem_image, Finset.mem_range, List.length_cons,
    Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨_, ⟨k, by omega, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨k, hk, rfl⟩, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨k + 1, by omega, rfl⟩

private theorem diamondLinks_subset_range (ds : List ℕ) :
    diamondLinks ds ⊆ Finset.range (diamondSize ds) := by
  induction ds with
  | nil => simp [diamondLinks, diamondSize, diamondLinkPos]
  | cons d ds ih =>
    intro p hp
    rw [diamondLinks_cons, Finset.mem_insert] at hp
    rw [Finset.mem_range, diamondSize_cons]
    rcases hp with rfl | hp
    · omega
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      have h := Finset.mem_range.mp (ih hq)
      simp only [shiftPart_apply]
      omega

private theorem zero_not_shiftPart (d : ℕ) (s : Finset ℕ) : 0 ∉ s.map (shiftPart d) := by
  rintro h
  obtain ⟨q, _, hq⟩ := Finset.mem_map.mp h
  simp only [shiftPart_apply] at hq
  omega

private theorem disjoint_head_shiftPart (d : ℕ) (s : Finset ℕ) :
    Disjoint (Finset.Icc 1 d) (s.map (shiftPart d)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hq
  have h := (Finset.mem_Icc.mp hp).2
  simp only [shiftPart_apply] at h
  omega

private theorem foldPositions_cons (d : ℕ) (ds : List ℕ) :
    foldPositions (d :: ds) = Finset.Icc 1 d ∪ (foldPositions ds).map (shiftPart d) := by
  ext p
  simp only [foldPositions, Finset.mem_filter, Finset.mem_range, diamondSize_cons,
    diamondLinks_cons, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, Finset.mem_map]
  by_cases hp : p ≤ d
  · have hx : ∀ q : ℕ, shiftPart d q ≠ p := fun q h => by
      simp only [shiftPart_apply] at h
      omega
    simp only [hx, and_false, exists_false, or_false, hp, and_true]
    omega
  · have he : p = shiftPart d (p - (d + 1)) := by
      simp only [shiftPart_apply]
      omega
    let q := p - (d + 1)
    rw [show p = shiftPart d q from he]
    simp only [shiftPart_apply, show ¬(d + 1 + q ≤ d) by omega, and_false, false_or,
      Nat.add_lt_add_iff_left, Nat.add_left_cancel_iff, exists_eq_right,
      show d + 1 + q ≠ 0 by omega, false_or]

private theorem card_diamondLinks (ds : List ℕ) : (diamondLinks ds).card = ds.length + 1 := by
  induction ds with
  | nil => simp [diamondLinks, diamondLinkPos]
  | cons d ds ih =>
    rw [diamondLinks_cons, Finset.card_insert_of_notMem (zero_not_shiftPart _ _),
      Finset.card_map, ih, List.length_cons]

private theorem card_foldPositions (ds : List ℕ) : (foldPositions ds).card = ds.sum := by
  induction ds with
  | nil => simp [foldPositions, diamondSize, diamondLinkPos, diamondLinks]
  | cons d ds ih =>
    rw [foldPositions_cons, Finset.card_union_of_disjoint (disjoint_head_shiftPart _ _),
      Finset.card_map, ih, Nat.card_Icc, List.sum_cons, Nat.add_sub_cancel]

private def DiamondOrdered (ds : List ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ k ∈ Finset.range ds.length, ∀ f ∈ Finset.Icc 1 (ds.getD k 0),
    b (diamondLinkPos ds k) ≤ b (diamondLinkPos ds k + f) ∧
      b (diamondLinkPos ds k + f) ≤ b (diamondLinkPos ds (k + 1))

private theorem diamondOrdered_cons (d : ℕ) (ds : List ℕ) (b : ℕ → ℕ) :
    DiamondOrdered (d :: ds) b ↔
      (∀ f : Fin d, b 0 ≤ b (f.val + 1) ∧ b (f.val + 1) ≤ b (d + 1)) ∧
        DiamondOrdered ds (fun p => b (shiftPart d p)) := by
  simp only [DiamondOrdered, Finset.mem_range, Finset.mem_Icc, List.length_cons]
  constructor
  · intro h
    refine ⟨fun f => ?_, fun k hk f hf => ?_⟩
    · simpa only [linkPos_zero, linkPos_cons_succ, Nat.zero_add, Nat.add_zero] using
        h 0 (by omega) (f.val + 1) ⟨by omega, f.isLt⟩
    · simpa only [shiftPart_apply, linkPos_cons_succ, Nat.add_assoc] using
        h (k + 1) (by omega) f hf
  · rintro ⟨head, tail⟩ k hk f hf
    cases k with
    | zero =>
      let i : Fin d := ⟨f - 1, by change 1 ≤ f ∧ f ≤ d at hf; omega⟩
      simpa only [linkPos_zero, linkPos_cons_succ, Nat.zero_add, Nat.add_zero,
        show i.val + 1 = f by dsimp [i]; omega] using head i
    | succ k =>
      simpa only [shiftPart_apply, linkPos_cons_succ, Nat.add_assoc] using tail k (by omega) f hf

private theorem first_le_part {ds : List ℕ} {b : ℕ → ℕ} (hpos : ∀ d ∈ ds, 1 ≤ d)
    (ho : DiamondOrdered ds b) {p : ℕ} (hp : p < diamondSize ds) : b 0 ≤ b p := by
  induction ds generalizing b p with
  | nil =>
    have h : p = 0 := by simpa [diamondSize, diamondLinkPos] using hp
    rw [h]
  | cons d ds ih =>
    have hd := hpos d (List.mem_cons_self ..)
    have ht : ∀ x ∈ ds, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    obtain ⟨hhead, htail⟩ := (diamondOrdered_cons d ds b).mp ho
    by_cases hp0 : p = 0
    · simp [hp0]
    by_cases hpd : p ≤ d
    · have h := (hhead ⟨p - 1, by omega⟩).1
      simpa only [show p - 1 + 1 = p by omega] using h
    · rw [diamondSize_cons] at hp
      let q := p - (d + 1)
      have he : shiftPart d q = p := by simp only [shiftPart_apply, q]; omega
      have hh := hhead ⟨0, hd⟩
      rw [← he]
      exact (hh.1.trans hh.2).trans (ih ht htail (by dsimp [q]; omega))

private theorem linkPos_lt_size (ds : List ℕ) (k : ℕ) : diamondLinkPos ds k < diamondSize ds := by
  induction ds generalizing k with
  | nil => simp [diamondLinkPos, diamondSize]
  | cons d ds ih =>
    rw [diamondSize_cons]
    cases k with
    | zero => simp
    | succ k => simpa only [linkPos_cons_succ, Nat.add_lt_add_iff_left] using ih k

private theorem linkPos_succ {ds : List ℕ} {k : ℕ} (hk : k < ds.length) :
    diamondLinkPos ds (k + 1) = diamondLinkPos ds k + ds.getD k 0 + 1 := by
  unfold diamondLinkPos
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Nat.add_assoc]

private def clipPart (ds : List ℕ) (b : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p < diamondSize ds then b p else 0

private theorem diamondOrdered_clip (ds : List ℕ) (b : ℕ → ℕ) :
    DiamondOrdered ds (clipPart ds b) ↔ DiamondOrdered ds b := by
  unfold DiamondOrdered
  apply forall₂_congr
  intro k hk
  apply forall₂_congr
  intro f hf
  have h := (Finset.mem_Icc.mp hf).2
  have h' := linkPos_succ (Finset.mem_range.mp hk)
  have hf' : diamondLinkPos ds k + f < diamondSize ds := by
    have hs := linkPos_lt_size ds (k + 1)
    omega
  simp only [clipPart, ite_eq_left (linkPos_lt_size ds k), ite_eq_left hf',
    ite_eq_left (linkPos_lt_size ds (k + 1))]

private theorem diamondOrdered_add_iff (ds : List ℕ) (b : ℕ → ℕ) (t : ℕ) :
    DiamondOrdered ds (fun p => t + b p) ↔ DiamondOrdered ds b := by
  simp only [DiamondOrdered, Nat.add_le_add_iff_left]

private structure SupportedDiamond (ds : List ℕ) where
  part : ℕ → ℕ
  outside : ∀ p, ¬p < diamondSize ds → part p = 0
  ordered : DiamondOrdered ds part

private theorem supportedDiamond_ext {ds : List ℕ} {a b : SupportedDiamond ds}
    (h : ∀ p, a.part p = b.part p) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

private abbrev AnchoredDiamond (ds : List ℕ) := {b : SupportedDiamond ds // b.part 0 = 0}

private def shiftDiamond {ds : List ℕ} (t : ℕ) (b : SupportedDiamond ds) : SupportedDiamond ds where
  part := clipPart ds (fun p => t + b.part p)
  outside _ hp := ite_eq_right hp
  ordered := (diamondOrdered_clip ..).mpr ((diamondOrdered_add_iff ..).mpr b.ordered)

private def lowerDiamond {ds : List ℕ} (b : SupportedDiamond ds) : AnchoredDiamond ds :=
  ⟨⟨fun p => b.part p - b.part 0, fun p h => by rw [b.outside p h]; simp,
    fun k hk f hf => ⟨Nat.sub_le_sub_right (b.ordered k hk f hf).1 _,
      Nat.sub_le_sub_right (b.ordered k hk f hf).2 _⟩⟩, Nat.sub_self _⟩

private def initialLinkEquiv {ds : List ℕ} (hpos : ∀ d ∈ ds, 1 ≤ d) :
    SupportedDiamond ds ≃ ℕ × AnchoredDiamond ds where
  toFun b := (b.part 0, lowerDiamond b)
  invFun a := shiftDiamond a.1 a.2.val
  left_inv b := by
    apply supportedDiamond_ext
    intro p
    by_cases hp : p < diamondSize ds
    · change clipPart ds (fun p => b.part 0 + (b.part p - b.part 0)) p = _
      simp only [clipPart, ite_eq_left hp]
      rw [Nat.add_comm, Nat.sub_add_cancel (first_le_part hpos b.ordered hp)]
    · exact (shiftDiamond _ _).outside p hp |>.trans (b.outside p hp).symm
  right_inv a := by
    have h := linkPos_lt_size ds 0
    rw [linkPos_zero] at h
    have h0 : (shiftDiamond a.1 a.2.val).part 0 = a.1 := by
      change clipPart ds (fun p => a.1 + a.2.val.part p) 0 = a.1
      rw [clipPart, ite_eq_left h, a.2.property, Nat.add_zero]
    apply Prod.ext h0
    apply Subtype.ext
    apply supportedDiamond_ext
    intro p
    change (shiftDiamond a.1 a.2.val).part p - (shiftDiamond a.1 a.2.val).part 0 = _
    rw [h0]
    by_cases hp : p < diamondSize ds
    · simp [shiftDiamond, clipPart, hp]
    · rw [(shiftDiamond _ _).outside p hp, a.2.val.outside p hp, Nat.zero_sub]

private noncomputable def supportedWeight {ds : List ℕ} (b : SupportedDiamond ds) : Weight :=
  degree (∑ p ∈ foldPositions ds, b.part p) (∑ p ∈ diamondLinks ds, b.part p)

private noncomputable def anchoredWeight {ds : List ℕ} (b : AnchoredDiamond ds) : Weight :=
  supportedWeight b.val

private theorem sum_shiftDiamond {ds : List ℕ} (b : SupportedDiamond ds) (t : ℕ)
    (s : Finset ℕ) (hs : s ⊆ Finset.range (diamondSize ds)) :
    ∑ p ∈ s, (shiftDiamond t b).part p = s.card * t + ∑ p ∈ s, b.part p := by
  trans ∑ p ∈ s, (t + b.part p)
  · apply Finset.sum_congr rfl
    intro p hp
    exact ite_eq_left (Finset.mem_range.mp (hs hp))
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem weight_shiftDiamond {ds : List ℕ} (b : SupportedDiamond ds) (t : ℕ) :
    supportedWeight (shiftDiamond t b) = t • degree ds.sum (ds.length + 1) + supportedWeight b := by
  have hf : foldPositions ds ⊆ Finset.range (diamondSize ds) := Finset.filter_subset _ _
  ext c
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> decide
  rcases hc with rfl | rfl
  · simp only [supportedWeight, Finsupp.add_apply, degree_nsmul, degree_zero,
      sum_shiftDiamond b t _ hf, card_foldPositions]
  · simp only [supportedWeight, Finsupp.add_apply, degree_nsmul, degree_one,
      sum_shiftDiamond b t _ (diamondLinks_subset_range ds), card_diamondLinks]

-- Removing the first block leaves a tail measured from the next link.
private def splitAnchored {d : ℕ} {ds : List ℕ} (b : AnchoredDiamond (d :: ds)) :
    LocalBlock d × AnchoredDiamond ds := by
  obtain ⟨hhead, htail⟩ := (diamondOrdered_cons d ds b.val.part).mp b.val.ordered
  let tail : SupportedDiamond ds :=
    ⟨fun p => b.val.part (shiftPart d p), fun p hp => b.val.outside _ (by
      simpa only [shiftPart_apply, diamondSize_cons, Nat.add_lt_add_iff_left] using hp), htail⟩
  exact (⟨(b.val.part (d + 1), fun f => b.val.part (f.val + 1)), fun f => (hhead f).2⟩,
    lowerDiamond tail)

private def joinPart {d : ℕ} {ds : List ℕ} (b : LocalBlock d × AnchoredDiamond ds)
    (p : ℕ) : ℕ :=
  if h0 : p = 0 then 0
  else if hp : p ≤ d then b.1.val.2 ⟨p - 1, by omega⟩
  else b.1.val.1 + b.2.val.part (p - (d + 1))

@[local simp] private theorem joinPart_zero {d : ℕ} {ds : List ℕ}
    (b : LocalBlock d × AnchoredDiamond ds) : joinPart b 0 = 0 := by
  simp [joinPart]

@[local simp] private theorem joinPart_fold {d : ℕ} {ds : List ℕ}
    (b : LocalBlock d × AnchoredDiamond ds) (f : Fin d) :
    joinPart b (f.val + 1) = b.1.val.2 f := by
  simp [joinPart, Nat.succ_le_of_lt f.isLt]

@[local simp] private theorem joinPart_tail {d : ℕ} {ds : List ℕ}
    (b : LocalBlock d × AnchoredDiamond ds) (p : ℕ) :
    joinPart b (shiftPart d p) = b.1.val.1 + b.2.val.part p := by
  simp only [joinPart, shiftPart_apply, dite_eq_right (show d + 1 + p ≠ 0 by omega),
    dite_eq_right (show ¬d + 1 + p ≤ d by omega), show d + 1 + p - (d + 1) = p by omega]

private theorem joinPart_next {d : ℕ} {ds : List ℕ} (b : LocalBlock d × AnchoredDiamond ds) :
    joinPart b (d + 1) = b.1.val.1 := by
  change joinPart b (shiftPart d 0) = b.1.val.1
  rw [joinPart_tail, b.2.property, Nat.add_zero]

private def joinAnchored {d : ℕ} {ds : List ℕ} (b : LocalBlock d × AnchoredDiamond ds) :
    AnchoredDiamond (d :: ds) :=
  ⟨⟨clipPart (d :: ds) (joinPart b), fun _ hp => ite_eq_right hp, by
      rw [diamondOrdered_clip, diamondOrdered_cons]
      refine ⟨fun f => ?_, ?_⟩
      · simpa only [joinPart_zero, joinPart_fold, joinPart_next] using
          And.intro (Nat.zero_le (b.1.val.2 f)) (b.1.property f)
      · simp only [joinPart_tail]
        exact (diamondOrdered_add_iff ..).mpr b.2.val.ordered⟩, by
    simp [clipPart]⟩

private theorem joinAnchored_part_tail {d : ℕ} {ds : List ℕ}
    (b : LocalBlock d × AnchoredDiamond ds) (p : ℕ) (hp : p < diamondSize ds) :
    (joinAnchored b).val.part (shiftPart d p) = b.1.val.1 + b.2.val.part p := by
  have h : shiftPart d p < diamondSize (d :: ds) := by
    simpa only [shiftPart_apply, diamondSize_cons, Nat.add_lt_add_iff_left] using hp
  exact (ite_eq_left h).trans (joinPart_tail b p)

private theorem joinAnchored_part_fold {d : ℕ} {ds : List ℕ}
    (b : LocalBlock d × AnchoredDiamond ds) (f : Fin d) :
    (joinAnchored b).val.part (f.val + 1) = b.1.val.2 f := by
  have h : f.val + 1 < diamondSize (d :: ds) := by
    rw [diamondSize_cons]
    have := f.isLt
    omega
  exact (ite_eq_left h).trans (joinPart_fold b f)

private theorem joinAnchored_part_next {d : ℕ} {ds : List ℕ}
    (b : LocalBlock d × AnchoredDiamond ds) :
    (joinAnchored b).val.part (d + 1) = b.1.val.1 := by
  have hp : 0 < diamondSize ds := by simpa only [linkPos_zero] using linkPos_lt_size ds 0
  have h := joinAnchored_part_tail b 0 hp
  simpa only [shiftPart_apply, Nat.add_zero, b.2.property] using h

private def anchoredConsEquiv {d : ℕ} {ds : List ℕ} (hpos : ∀ x ∈ ds, 1 ≤ x) :
    AnchoredDiamond (d :: ds) ≃ LocalBlock d × AnchoredDiamond ds where
  toFun := splitAnchored
  invFun := joinAnchored
  left_inv b := by
    apply Subtype.ext
    apply supportedDiamond_ext
    intro p
    by_cases hp : p < diamondSize (d :: ds)
    · by_cases hp0 : p = 0
      · rw [hp0, (joinAnchored _).property, b.property]
      by_cases hd : p ≤ d
      · let f : Fin d := ⟨p - 1, by omega⟩
        rw [show p = f.val + 1 by dsimp [f]; omega, joinAnchored_part_fold]
        rfl
      · let q := p - (d + 1)
        have hq : q < diamondSize ds := by rw [diamondSize_cons] at hp; dsimp [q]; omega
        have he : p = shiftPart d q := by simp only [shiftPart_apply, q]; omega
        rw [he, joinAnchored_part_tail _ _ hq]
        change b.val.part (d + 1) + (b.val.part (shiftPart d q) - b.val.part (d + 1)) = _
        have ht := ((diamondOrdered_cons d ds _).mp b.val.ordered).2
        have h := first_le_part hpos ht hq
        change b.val.part (d + 1) ≤ b.val.part (shiftPart d q) at h
        rw [Nat.add_comm, Nat.sub_add_cancel h]
    · exact ((joinAnchored _).val.outside p hp).trans (b.val.outside p hp).symm
  right_inv b := by
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact joinAnchored_part_next b
      · funext f
        exact joinAnchored_part_fold b f
    · apply Subtype.ext
      apply supportedDiamond_ext
      intro p
      change (joinAnchored b).val.part (shiftPart d p) - (joinAnchored b).val.part (d + 1) = _
      rw [joinAnchored_part_next]
      by_cases hp : p < diamondSize ds
      · rw [joinAnchored_part_tail _ _ hp, Nat.add_sub_cancel_left]
      · have ho : ¬shiftPart d p < diamondSize (d :: ds) := by
          simpa only [shiftPart_apply, diamondSize_cons, Nat.add_lt_add_iff_left] using hp
        rw [(joinAnchored b).val.outside _ ho, b.2.val.outside p hp, Nat.zero_sub]

private theorem sum_head_folds (d : ℕ) (b : ℕ → ℕ) :
    ∑ p ∈ Finset.Icc 1 d, b p = ∑ f : Fin d, b (f.val + 1) := by
  symm
  apply Finset.sum_bij (fun (f : Fin d) _ => f.val + 1)
  · intro f _
    exact Finset.mem_Icc.mpr ⟨by omega, f.isLt⟩
  · intro f _ g _ h
    exact Fin.ext (by omega)
  · intro p hp
    obtain ⟨h1, hd⟩ := Finset.mem_Icc.mp hp
    exact ⟨⟨p - 1, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
  · intros
    rfl

private theorem sum_joinAnchored_tail {d : ℕ} {ds : List ℕ}
    (b : LocalBlock d × AnchoredDiamond ds) (s : Finset ℕ)
    (hs : s ⊆ Finset.range (diamondSize ds)) :
    ∑ p ∈ s.map (shiftPart d), (joinAnchored b).val.part p =
      s.card * b.1.val.1 + ∑ p ∈ s, b.2.val.part p := by
  rw [Finset.sum_map]
  trans ∑ p ∈ s, (b.1.val.1 + b.2.val.part p)
  · exact Finset.sum_congr rfl fun p hp => joinAnchored_part_tail b p (Finset.mem_range.mp (hs hp))
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem weight_joinAnchored {d : ℕ} {ds : List ℕ}
    (b : LocalBlock d × AnchoredDiamond ds) :
    anchoredWeight (joinAnchored b) =
      blockWeight (ds.length + 1) ds.sum b.1 + anchoredWeight b.2 := by
  have hf : foldPositions ds ⊆ Finset.range (diamondSize ds) := Finset.filter_subset _ _
  ext c
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> decide
  rcases hc with rfl | rfl
  · simp only [anchoredWeight, supportedWeight, Finsupp.add_apply, blockWeight, degree_zero,
      foldPositions_cons d ds, Finset.sum_union (disjoint_head_shiftPart _ _), sum_head_folds,
      joinAnchored_part_fold, sum_joinAnchored_tail b _ hf, card_foldPositions]
    ac_rfl
  · simp only [anchoredWeight, supportedWeight, Finsupp.add_apply, blockWeight, degree_one,
      diamondLinks_cons d ds, Finset.sum_insert (zero_not_shiftPart _ _), (joinAnchored b).property,
      zero_add, sum_joinAnchored_tail b _ (diamondLinks_subset_range ds), card_diamondLinks]

private theorem supportedWeight_eq {ds : List ℕ} (b : SupportedDiamond ds) (e : Weight) :
    supportedWeight b = e ↔ IsMultifoldDiamond ds (e 0) (e 1) b.part := by
  simp only [supportedWeight, degree_eq_iff, foldPositions, IsMultifoldDiamond]
  exact ⟨fun h => ⟨b.ordered, h⟩, And.right⟩

private theorem supported_part_le_weight {ds : List ℕ} (b : SupportedDiamond ds) (e : Weight)
    (hb : supportedWeight b = e) (p : ℕ) (hp : p < diamondSize ds) : b.part p ≤ e 0 + e 1 := by
  have hw := (supportedWeight_eq b e).mp hb
  by_cases h : p ∈ diamondLinks ds
  · have hl := Finset.single_le_sum (f := b.part) (fun i _ => Nat.zero_le (b.part i)) h
    rw [hw.2.2] at hl
    omega
  · have hm : p ∈ foldPositions ds := by simp [foldPositions, hp, h]
    have hf := Finset.single_le_sum (f := b.part) (fun i _ => Nat.zero_le (b.part i)) hm
    change (∑ p ∈ (Finset.range (diamondSize ds)).filter (· ∉ diamondLinks ds), b.part p) ≥
      b.part p at hf
    rw [hw.2.1] at hf
    omega

private def boundedSupportedEquiv (ds : List ℕ) (e : Weight) :
    ↥((Finset.univ : Finset (Fin (diamondSize ds) → Fin (e 0 + e 1 + 1))).filter
        (fun a => IsMultifoldDiamond ds (e 0) (e 1) (diamondPart a))) ≃
      {b : SupportedDiamond ds // supportedWeight b = e} where
  toFun a := by
    have ha := (Finset.mem_filter.mp a.2).2
    exact ⟨⟨diamondPart a.1, fun p hp => dite_eq_right hp, ha.1⟩, (supportedWeight_eq ..).mpr ha⟩
  invFun b := by
    let a : Fin (diamondSize ds) → Fin (e 0 + e 1 + 1) := fun p =>
      ⟨b.1.part p, Nat.lt_succ_of_le (supported_part_le_weight b.1 e b.2 p p.isLt)⟩
    have ha : diamondPart a = b.1.part := by
      funext p
      by_cases hp : p < diamondSize ds
      · exact dite_eq_left hp
      · rw [diamondPart, dite_eq_right hp, b.1.outside p hp]
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ (supportedWeight_eq ..).mp b.2⟩⟩
  left_inv a := by
    apply Subtype.ext
    funext p
    apply Fin.ext
    exact dite_eq_left p.isLt
  right_inv b := by
    apply Subtype.ext
    apply supportedDiamond_ext
    intro p
    by_cases hp : p < diamondSize ds
    · exact dite_eq_left hp
    · change diamondPart _ p = _
      rw [diamondPart, dite_eq_right hp, b.1.outside p hp]

private theorem finite_supportedWeight (ds : List ℕ) :
    FiniteWeightFibers (supportedWeight (ds := ds)) := fun e =>
  Finite.of_equiv _ (boundedSupportedEquiv ds e)

private theorem series_eq_supportedWeight (ds : List ℕ) :
    multifoldDiamondSeries ds = weightEnum (supportedWeight (ds := ds)) := by
  ext e
  rw [coeff_weightEnum _ (finite_supportedWeight ds)]
  rw [← Nat.card_congr (boundedSupportedEquiv ds e), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

private theorem finite_anchoredWeight (ds : List ℕ) :
    FiniteWeightFibers (anchoredWeight (ds := ds)) := by
  intro e
  have := finite_supportedWeight ds e
  exact Finite.of_injective (fun b : {b : AnchoredDiamond ds // anchoredWeight b = e} =>
    (⟨b.val.val, b.property⟩ : {b : SupportedDiamond ds // supportedWeight b = e}))
    (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun c : {x // supportedWeight x = e} =>
      c.val) h)))

private theorem anchoredWeight_nil : weightEnum (anchoredWeight (ds := [])) = 1 := by
  let b : AnchoredDiamond [] := ⟨⟨fun _ => 0, fun _ _ => rfl, by simp [DiamondOrdered]⟩, rfl⟩
  have hb (x : AnchoredDiamond []) : x = b := by
    apply Subtype.ext
    apply supportedDiamond_ext
    intro p
    change x.val.part p = 0
    by_cases hp : p = 0
    · rw [hp, x.property]
    · apply x.val.outside
      simpa [diamondSize, diamondLinkPos] using hp
  let _ : Unique (AnchoredDiamond []) := ⟨⟨b⟩, hb⟩
  have hweight : anchoredWeight b = 0 := by simp [anchoredWeight, supportedWeight, b, degree]
  rw [weightEnum_fintype, Finset.univ_unique, Finset.sum_singleton]
  change monomial (anchoredWeight b) (1 : ℤ) = 1
  rw [hweight, monomial_zero_eq_C_apply, map_one]

private theorem anchoredWeight_cons (d : ℕ) {ds : List ℕ} (ht : ∀ x ∈ ds, 1 ≤ x) :
    weightEnum (anchoredWeight (ds := d :: ds)) =
      weightEnum (blockWeight (d := d) (ds.length + 1) ds.sum) *
        weightEnum (anchoredWeight (ds := ds)) := by
  rw [← weightEnum_prod _ _ (finite_blockWeight (Nat.succ_pos _)) (finite_anchoredWeight ds)]
  refine weightEnum_equiv (anchoredConsEquiv (d := d) ht) ?_
  intro b
  have h := weight_joinAnchored (anchoredConsEquiv (d := d) ht b)
  rwa [show joinAnchored (anchoredConsEquiv (d := d) ht b) = b from
    (anchoredConsEquiv ht).symm_apply_apply b] at h

private def diamondFactors {R : Type*} [CommMonoid R] (f : ℕ → ℕ → ℕ → R) (ds : List ℕ) : R :=
  ∏ k ∈ Finset.Icc 1 ds.length, f (ds.getD (k - 1) 0) ((ds.drop k).sum) (ds.length - k + 1)

private theorem diamondFactors_cons {R : Type*} [CommMonoid R] (f : ℕ → ℕ → ℕ → R)
    (d : ℕ) (ds : List ℕ) :
    diamondFactors f (d :: ds) = f d ds.sum (ds.length + 1) * diamondFactors f ds := by
  let e : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h => Nat.add_right_cancel h⟩
  have he (k : ℕ) : e k = k + 1 := rfl
  have hs : Finset.Icc 1 (ds.length + 1) = insert 1 ((Finset.Icc 1 ds.length).map e) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, he]
    constructor
    · rintro ⟨h1, hlen⟩
      by_cases hk : k = 1
      · exact Or.inl hk
      · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨j, ⟨h1, hlen⟩, rfl⟩) <;> omega
  have hnot : 1 ∉ (Finset.Icc 1 ds.length).map e := by
    simp only [Finset.mem_map, Finset.mem_Icc, he]
    rintro ⟨k, ⟨h1, _⟩, hk⟩
    omega
  rw [diamondFactors, List.length_cons, hs, Finset.prod_insert hnot, Finset.prod_map,
    diamondFactors]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have h1 := (Finset.mem_Icc.mp hk).1
  cases k with
  | zero => omega
  | succ k => simp [he]

private noncomputable def diamondDenominator (d s n : ℕ) : WeightSeries :=
  ∏ j ∈ Finset.range (d + 1), (1 - X (0 : Fin 2) ^ (s + d - j) * X 1 ^ n)

private noncomputable def diamondNumerator (d s n : ℕ) : WeightSeries :=
  eulerMahonian WeightSeries d (X 0 ^ s * X 1 ^ n) (X 0)

private theorem anchored_cancel (ds : List ℕ) (hpos : ∀ d ∈ ds, 1 ≤ d) :
    diamondFactors diamondDenominator ds * weightEnum (anchoredWeight (ds := ds)) =
      diamondFactors diamondNumerator ds := by
  induction ds with
  | nil => simp [anchoredWeight_nil, diamondFactors]
  | cons d ds ih =>
    have ht : ∀ x ∈ ds, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    rw [diamondFactors_cons, diamondFactors_cons, anchoredWeight_cons d ht]
    calc
      _ = (diamondDenominator d ds.sum (ds.length + 1) *
          weightEnum (blockWeight (d := d) (ds.length + 1) ds.sum)) *
          (diamondFactors diamondDenominator ds * weightEnum (anchoredWeight (ds := ds))) := by ring
      _ = _ := by
        rw [ih ht]
        congr 1
        exact block_cancel d (ds.length + 1) ds.sum (Nat.succ_pos _)

private theorem series_split_initial (ds : List ℕ) (hpos : ∀ d ∈ ds, 1 ≤ d) :
    multifoldDiamondSeries ds = weightEnum (fun t : ℕ => t • degree ds.sum (ds.length + 1)) *
      weightEnum (anchoredWeight (ds := ds)) := by
  have h0 : 0 < degree ds.sum (ds.length + 1) 1 := by simp
  rw [series_eq_supportedWeight, ← weightEnum_prod _ _ (finiteWeightFibers_nsmul _ h0)
    (finite_anchoredWeight ds)]
  apply weightEnum_equiv (initialLinkEquiv hpos)
  intro b
  have h := weight_shiftDiamond ((initialLinkEquiv hpos) b).2.val ((initialLinkEquiv hpos) b).1
  rwa [show shiftDiamond ((initialLinkEquiv hpos) b).1 ((initialLinkEquiv hpos) b).2.val = b from
    (initialLinkEquiv hpos).symm_apply_apply b] at h

/-- **Product formula for multifold partition diamonds.** Let $d_1, \dots, d_M$ be positive
integers with $M \ge 1$, and let $\omega_k = \sum_{m=k+1}^{M} d_m$ for $0 \le k \le M$. Let
$\sigma_{d_1, \dots, d_M}(a, b)$ be the generating function of multifold partition diamonds of
shape $(d_1, \dots, d_M)$, where $a$ marks the fold sum and $b$ marks the link sum, and let
$E_d(x, y) = \sum_{\tau} x^{\mathrm{des}(\tau)} y^{\mathrm{maj}(\tau)}$ be the Euler–Mahonian
polynomial, summed over the permutations $\tau$ of $\{1, \dots, d\}$. Then the following
identity holds in $\mathbb{Z}[[a, b]]$:

$$\left(1 - a^{\omega_0} b^{M+1}\right) \prod_{k=1}^{M} \prod_{j=0}^{d_k}
\left(1 - a^{\omega_k + d_k - j} b^{M-k+1}\right) \cdot \sigma_{d_1, \dots, d_M}(a, b) =
\prod_{k=1}^{M} E_{d_k}\left(a^{\omega_k} b^{M-k+1}, a\right).$$

The $k$th diamond (with $d_k$ folds) is the $k$th from the smallest part, as in the paper's poset
$\{1\} \oplus Q_{d_1} \oplus \dots \oplus Q_{d_M}$. If the parts are read in the opposite order,
the formula holds only for the reversed sequence: for $(d_1, d_2) = (1, 2)$ the coefficient of
$ab$ would be $1$, not $2$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Theorem 3 (`integers-2026-A13-thm-3`). -/
public theorem multifoldPartitionDiamond_genFun (ds : List ℕ) (hds : ds ≠ [])
    (hpos : ∀ d ∈ ds, 1 ≤ d) :
    (1 - MvPowerSeries.X 0 ^ ds.sum * MvPowerSeries.X 1 ^ (ds.length + 1)) *
        (∏ k ∈ Finset.Icc 1 ds.length, ∏ j ∈ Finset.range (ds.getD (k - 1) 0 + 1),
          (1 - MvPowerSeries.X 0 ^ ((ds.drop k).sum + ds.getD (k - 1) 0 - j) *
            MvPowerSeries.X 1 ^ (ds.length - k + 1))) *
        multifoldDiamondSeries ds =
      ∏ k ∈ Finset.Icc 1 ds.length, eulerMahonian (MvPowerSeries (Fin 2) ℤ) (ds.getD (k - 1) 0)
        (MvPowerSeries.X 0 ^ (ds.drop k).sum * MvPowerSeries.X 1 ^ (ds.length - k + 1))
        (MvPowerSeries.X 0) := by
  let A : WeightSeries := 1 - X (0 : Fin 2) ^ ds.sum * X 1 ^ (ds.length + 1)
  let B := weightEnum (fun t : ℕ => t • degree ds.sum (ds.length + 1))
  change A * diamondFactors diamondDenominator ds * multifoldDiamondSeries ds =
    diamondFactors diamondNumerator ds
  have hlen : 0 < ds.length := List.length_pos_iff.mpr hds
  have hbase : A * B = 1 := by
    simpa only [A, B, monomial_eq_X_pow_mul, degree_zero, degree_one] using
      one_sub_monomial_mul_weightEnum_nsmul (degree ds.sum (ds.length + 1))
        (by rw [degree_one]; omega)
  rw [series_split_initial ds hpos]
  change A * diamondFactors diamondDenominator ds *
    (B * weightEnum (anchoredWeight (ds := ds))) = _
  calc
    _ = (A * B) * (diamondFactors diamondDenominator ds *
        weightEnum (anchoredWeight (ds := ds))) := by ring
    _ = _ := by rw [hbase, one_mul, anchored_cancel ds hpos]

private theorem prod_reflect_Icc {S : Type*} [CommMonoid S] (M : ℕ) (f : ℕ → S) :
    ∏ k ∈ Finset.Icc 1 M, f (M + 1 - k) = ∏ k ∈ Finset.Icc 1 M, f k := by
  apply Finset.prod_bij (fun k _ => M + 1 - k)
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk l hl he
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hl₁, hl₂⟩ := Finset.mem_Icc.mp hl
    omega
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    exact ⟨M + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rfl

/-- **Product formula for equal-fold partition diamonds.** Let $d$ and $M$ be positive integers.
Let $\sigma_{d,M}(a, b)$ be the generating function of multifold partition diamonds of shape
$(d, \dots, d)$ ($M$ copies), where $a$ marks the fold sum and $b$ marks the link sum, and let
$E_d(x, y) = \sum_{\tau} x^{\mathrm{des}(\tau)} y^{\mathrm{maj}(\tau)}$ be the Euler–Mahonian
polynomial, summed over the permutations $\tau$ of $\{1, \dots, d\}$. Then the following
identity holds in $\mathbb{Z}[[a, b]]$:

$$\left(1 - a^{Md} b^{M+1}\right) \prod_{n=1}^{M} \prod_{j=0}^{d} \left(1 - a^{nd-j} b^{n}\right)
\cdot \sigma_{d,M}(a, b) = \prod_{n=1}^{M} E_d\left(a^{(n-1)d} b^{n}, a\right).$$

Equivalently, $\sigma_{d,M}(a, b)$ is the product of the $E_d(a^{(n-1)d} b^n, a)$ divided by
$(1 - a^{Md} b^{M+1}) \prod_{n=1}^{M} \prod_{j=0}^{d} (1 - a^{nd-j} b^n)$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Theorem 2 (`integers-2026-A13-thm-2`). -/
public theorem partitionDiamond_genFun (d M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) :
    (1 - MvPowerSeries.X 0 ^ (M * d) * MvPowerSeries.X 1 ^ (M + 1)) *
        (∏ n ∈ Finset.Icc 1 M, ∏ j ∈ Finset.range (d + 1),
          (1 - MvPowerSeries.X 0 ^ (n * d - j) * MvPowerSeries.X 1 ^ n)) *
        multifoldDiamondSeries (List.replicate M d) =
      ∏ n ∈ Finset.Icc 1 M, eulerMahonian (MvPowerSeries (Fin 2) ℤ) d
        (MvPowerSeries.X 0 ^ ((n - 1) * d) * MvPowerSeries.X 1 ^ n) (MvPowerSeries.X 0) := by
  have hr : List.replicate M d ≠ [] := by
    intro he
    have h0 : M = 0 := by
      simpa only [List.length_replicate, List.length_nil] using congrArg List.length he
    omega
  have hp : ∀ x ∈ List.replicate M d, 1 ≤ x := by
    intro x hx
    have he : x = d := List.eq_of_mem_replicate hx
    exact he.symm ▸ hd
  have h := multifoldPartitionDiamond_genFun (List.replicate M d) hr hp
  simp only [List.length_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at h
  have hD : (∏ k ∈ Finset.Icc 1 M,
      ∏ j ∈ Finset.range ((List.replicate M d).getD (k - 1) 0 + 1),
        ((1 : WeightSeries) - X (0 : Fin 2) ^ (((List.replicate M d).drop k).sum +
            (List.replicate M d).getD (k - 1) 0 - j) * X 1 ^ (M - k + 1))) =
      ∏ n ∈ Finset.Icc 1 M, ∏ j ∈ Finset.range (d + 1),
        ((1 : WeightSeries) - X (0 : Fin 2) ^ (n * d - j) * X 1 ^ n) := by
    rw [← prod_reflect_Icc M (fun n => ∏ j ∈ Finset.range (d + 1),
      ((1 : WeightSeries) - X (0 : Fin 2) ^ (n * d - j) * X 1 ^ n))]
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hk
    have hget : (List.replicate M d).getD (k - 1) 0 = d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by omega : k - 1 < M)]
      rfl
    have hn : M - k + 1 = M + 1 - k := by omega
    rw [hget, List.drop_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id, hn]
    rw [← hn, Nat.add_mul, one_mul]
  have hN : (∏ k ∈ Finset.Icc 1 M, eulerMahonian (MvPowerSeries (Fin 2) ℤ)
      ((List.replicate M d).getD (k - 1) 0)
      (X 0 ^ ((List.replicate M d).drop k).sum * X 1 ^ (M - k + 1)) (X 0)) =
      ∏ n ∈ Finset.Icc 1 M, eulerMahonian (MvPowerSeries (Fin 2) ℤ) d
        (X 0 ^ ((n - 1) * d) * X 1 ^ n) (X 0) := by
    rw [← prod_reflect_Icc M (fun n => eulerMahonian (MvPowerSeries (Fin 2) ℤ) d
      (X 0 ^ ((n - 1) * d) * X 1 ^ n) (X 0))]
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hk
    have hget : (List.replicate M d).getD (k - 1) 0 = d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt (by omega : k - 1 < M)]
      rfl
    rw [hget, List.drop_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    rw [show M + 1 - k - 1 = M - k by omega, show M - k + 1 = M + 1 - k by omega]
  rw [hD, hN] at h
  exact h

section SchmidtBlocks

open MvPowerSeries

-- The second degree alone records the link weight. Keeping the first degree zero avoids
-- evaluating a formal power series at a unit, which is not a formal substitution.
private noncomputable def linkBlockWeight (m : ℕ) {d : ℕ} (p : LocalBlock d) : Weight :=
  degree 0 (m * p.1.1)

private lemma finite_linkBlockWeight {m d : ℕ} (hm : 0 < m) :
    FiniteWeightFibers (@linkBlockWeight m d) := by
  intro e
  have bound (p : {z : LocalBlock d // linkBlockWeight m z = e}) : p.val.1.1 ≤ e 1 := by
    have h := congrArg (fun f : Weight => f 1) p.property
    simp only [linkBlockWeight, degree_one] at h
    exact h ▸ Nat.le_mul_of_pos_left _ hm
  apply Finite.of_injective (fun p : {z : LocalBlock d // linkBlockWeight m z = e} =>
    ((⟨p.val.1.1, Nat.lt_succ_of_le (bound p)⟩ : Fin (e 1 + 1)),
      fun j : Fin d => (⟨p.val.1.2 j,
        Nat.lt_succ_of_le ((p.val.2 j).trans (bound p))⟩ : Fin (e 1 + 1))))
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun z => (z.1 : ℕ)) h
  · funext j
    exact congrArg (fun z => (z.2 j : ℕ)) h

private lemma linkBlock_gaps {m d : ℕ} (τ : Equiv.Perm (Fin d)) (g : Fin (d + 1) → ℕ) :
    linkBlockWeight m ((blockGaps d).symm (τ, g)) =
      degree 0 (m * permDes τ) + ∑ j, g j • degree 0 m := by
  ext a
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> decide
  rcases ha with rfl | rfl
  · simp [linkBlockWeight, degree_nsmul]
  · simp [linkBlockWeight, degree_nsmul, blockGaps_symm_upper,
      Nat.mul_add, Finset.mul_sum, mul_comm]

private lemma linkPerm_series (m d : ℕ) :
    weightEnum (fun τ : Equiv.Perm (Fin d) => degree 0 (m * permDes τ)) =
      eulerMahonian WeightSeries d (X 1 ^ m) 1 := by
  rw [weightEnum_fintype, eulerMahonian]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [monomial_eq_X_pow_mul]
  simp [pow_mul]

private lemma link_local_series (m d : ℕ) (hm : 0 < m) :
    (1 - X (1 : Fin 2) ^ m) ^ (d + 1) * weightEnum (linkBlockWeight m (d := d)) =
      eulerMahonian WeightSeries d (X 1 ^ m) 1 := by
  let e := degree 0 m
  let G := weightEnum (fun j : ℕ => j • e)
  have he : 0 < e 1 := by simpa [e] using hm
  have HG : (1 - X (1 : Fin 2) ^ m) * G = 1 := by
    simpa [G, e, monomial_eq_X_pow_mul] using one_sub_monomial_mul_weightEnum_nsmul e he
  have fac : weightEnum (linkBlockWeight m (d := d)) =
      weightEnum (fun τ : Equiv.Perm (Fin d) => degree 0 (m * permDes τ)) *
        ∏ _ : Fin (d + 1), G := by
    rw [← weightEnum_pi (fun (_ : Fin (d + 1)) (j : ℕ) => j • e)
      (fun _ => finiteWeightFibers_nsmul e he)]
    rw [← weightEnum_prod _ _ (fun _ => inferInstance)
      (finiteWeightFibers_pi _ (fun _ => finiteWeightFibers_nsmul e he))]
    apply weightEnum_equiv (blockGaps d)
    intro z
    simpa [e] using linkBlock_gaps (m := m) ((blockGaps d) z).1 ((blockGaps d) z).2
  rw [fac, linkPerm_series]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_left_comm, ← mul_pow, HG, one_pow, mul_one]

private def linkVal (d : ℕ) (a : ℕ →₀ ℕ) (k : ℕ) : ℕ := a (k * (d + 1))

private def linkOrdered (d : ℕ) (a : ℕ →₀ ℕ) : Prop :=
  ∀ k f : ℕ, 1 ≤ f → f ≤ d →
    a (k * (d + 1) + f) ≤ linkVal d a k ∧ linkVal d a (k + 1) ≤ a (k * (d + 1) + f)

private def linkSum (d : ℕ) (a : ℕ →₀ ℕ) : ℕ :=
  (a.support.filter fun p => p % (d + 1) = 0).sum a

private lemma link_antitone {d : ℕ} (hd : 1 ≤ d) {a : ℕ →₀ ℕ} (ha : linkOrdered d a) :
    Antitone (linkVal d a) := antitone_nat_of_succ_le fun k =>
  (ha k 1 le_rfl hd).2.trans (ha k 1 le_rfl hd).1

private lemma link_sum_range {d N : ℕ} (a : ℕ →₀ ℕ) (hout : ∀ k, N ≤ k → linkVal d a k = 0) :
    linkSum d a = ∑ k ∈ Finset.range N, linkVal d a k := by
  classical
  let s := (Finset.range N).image (fun k => k * (d + 1))
  have hsub : (a.support.filter fun p => p % (d + 1) = 0) ⊆ s := by
    intro p hp
    obtain ⟨hs, hmod⟩ := Finset.mem_filter.mp hp
    let k := p / (d + 1)
    have he : k * (d + 1) = p := by
      simpa [k, hmod] using Nat.mod_add_div' p (d + 1)
    have hk : k < N := by
      by_contra! hn
      have h := hout k hn
      exact Finsupp.mem_support_iff.mp hs (he ▸ h : a p = 0)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, he⟩
  calc
    linkSum d a = ∑ p ∈ s, a p := by
      apply Finset.sum_subset hsub
      intro p hp h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      by_contra! hn
      exact h (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hn, by simp⟩)
    _ = _ := Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)

private lemma link_zero_after {d : ℕ} (hd : 1 ≤ d) {a : ℕ →₀ ℕ} (ha : linkOrdered d a)
    {N : ℕ} (hw : linkSum d a ≤ N) {k : ℕ} (hk : N ≤ k) : linkVal d a k = 0 := by
  classical
  by_contra! hn
  have hpos (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : 1 ≤ linkVal d a j :=
    (Nat.pos_of_ne_zero hn).trans_le (link_antitone hd ha (by simpa using hj))
  have hle : k + 1 ≤ ∑ j ∈ Finset.range (k + 1), linkVal d a j := by
    simpa using Finset.sum_le_sum hpos
  have limage : (Finset.range (k + 1)).image (fun j => j * (d + 1)) ⊆
      a.support.filter (fun p => p % (d + 1) = 0) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (hpos j hj)), by simp⟩
  have hn' : ∑ j ∈ Finset.range (k + 1), linkVal d a j ≤ linkSum d a := by
    unfold linkVal linkSum
    have heq : ∑ j ∈ (Finset.range (k + 1)).image (fun j => j * (d + 1)), a j =
        ∑ j ∈ Finset.range (k + 1), a (j * (d + 1)) :=
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)
    rw [← heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg limage (by intros; omega)
  omega

private abbrev Blocks (N d : ℕ) := Fin N → LocalBlock d

private def tailLink {d N : ℕ} (b : Blocks N d) (k : ℕ) :=
  ∑ j : Fin N, if k ≤ (j : ℕ) then (b j).1.1 else 0

private lemma tailLink_out {d N k : ℕ} (b : Blocks N d) (h : N ≤ k) : tailLink b k = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  exact ite_eq_right (by omega)

private lemma tailLink_succ {d N : ℕ} (b : Blocks N d) (k : Fin N) :
    tailLink b k = (b k).1.1 + tailLink b ((k : ℕ) + 1) := by
  unfold tailLink
  have one : (b k).1.1 = ∑ j : Fin N, if k = j then (b j).1.1 else 0 := by simp
  conv_rhs => rw [one, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k = j
  · subst j; simp
  · have hne : k.val ≠ j.val := fun he => h (Fin.ext he)
    by_cases hlt : k.val ≤ j.val <;>
      simp [h, hlt, show (k.val + 1 ≤ j.val) ↔ (k.val ≤ j.val) by omega]

private def blockEntry {d N : ℕ} (b : Blocks N d) (p : ℕ) :=
  let k := p / (d + 1)
  let r := p % (d + 1)
  if hk : k < N then
    if hr : r = 0 then tailLink b k
    else tailLink b (k + 1) + (b ⟨k, hk⟩).1.2 ⟨r - 1, by
      dsimp [r]; have := Nat.mod_lt p (by omega : 0 < d + 1); omega⟩
  else 0

private noncomputable def encodeBlocks {d N : ℕ} (b : Blocks N d) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range (N * (d + 1))) (blockEntry b) (by
    intro p h; rw [Finset.mem_range, ← Nat.div_lt_iff_lt_mul (by omega : 0 < d + 1)]
    by_contra! hl; exact h (by simp [blockEntry, hl.not_gt]))

private lemma enc_link {d N : ℕ} (b : Blocks N d) (k : ℕ) :
    linkVal d (encodeBlocks b) k = tailLink b k := by
  by_cases h : k < N
  · simp [linkVal, encodeBlocks, blockEntry, h]
  · simp [linkVal, encodeBlocks, blockEntry, h, tailLink_out b (Nat.le_of_not_gt h)]

private lemma enc_fold {d N : ℕ} (b : Blocks N d) (k : Fin N) (j : Fin d) :
    encodeBlocks b ((k : ℕ) * (d+1) + ((j : ℕ)+1)) =
      tailLink b ((k : ℕ)+1) + (b k).1.2 j := by
  have hr : (j : ℕ)+1 < d+1 := by omega
  have hdiv : ((k : ℕ)*(d+1)+(j+1)) / (d+1) = k := by
    rw [Nat.mul_comm (k : ℕ) (d + 1), Nat.mul_add_div (by omega : 0 < d + 1),
      Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : ((k : ℕ)*(d+1)+(j+1)) % (d+1) = (j:ℕ)+1 := by simp [Nat.mod_eq_of_lt hr]
  simp [encodeBlocks, blockEntry, hdiv, hmod, k.isLt]

private def decodeBlocks (d N : ℕ) (a : ℕ →₀ ℕ) (ha : linkOrdered d a) : Blocks N d :=
  fun k => ⟨(linkVal d a k - linkVal d a (k+1), fun f =>
    a (k.val * (d+1) + (f.val+1)) - linkVal d a (k+1)), fun f =>
      Nat.sub_le_sub_right (ha k (f.val+1) (by omega) (by omega)).1 _⟩

private def blockTotal {d N : ℕ} (b : Blocks N d) : ℕ := ∑ k : Fin N, ((k : ℕ) + 1) * (b k).1.1

private lemma tailLink_total {d N : ℕ} (b : Blocks N d) :
    (∑ k ∈ Finset.range N, tailLink b k) = blockTotal b := by
  unfold tailLink blockTotal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : (Finset.range N).filter (fun k => k ≤ j.val) = Finset.range (j.val+1) := by
    ext k; simp; omega
  rw [← Finset.sum_filter, eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rfl

private lemma enc_ordered {d N : ℕ} (b : Blocks N d) : linkOrdered d (encodeBlocks b) := by
  intro k f hf hfd
  by_cases hk : k < N
  · let u : Fin N := ⟨k,hk⟩
    let j : Fin d := ⟨f-1, by omega⟩
    have h := enc_fold b u j
    have hj : (j : ℕ) + 1 = f := by dsimp [j]; omega
    change encodeBlocks b (k * (d+1) + ((j:ℕ)+1)) = tailLink b (k+1) + (b u).1.2 j at h
    rw [hj] at h
    rw [h,enc_link,enc_link]
    have htail := tailLink_succ b u
    change tailLink b k = (b u).1.1 + tailLink b (k+1) at htail
    rw [htail]
    have := (b u).2 j
    omega
  · have hdiv : (k*(d+1)+f) / (d+1) = k := by
      rw [Nat.mul_comm k (d+1), Nat.mul_add_div (by omega : 0 < d+1),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [enc_link,enc_link,tailLink_out b (by omega : N ≤ k),tailLink_out b (by omega : N ≤ k+1)]
    simp [encodeBlocks, blockEntry, hdiv, hk]

private lemma enc_weight {d N : ℕ} (b : Blocks N d) :
    linkSum d (encodeBlocks b) = blockTotal b := by
  rw [link_sum_range (N := N) _ (fun k hk => (enc_link b k).trans (tailLink_out b hk))]
  simpa only [enc_link] using tailLink_total b

private lemma dec_tail {d N : ℕ} (hd : 1 ≤ d) {a : ℕ →₀ ℕ} (ha : linkOrdered d a)
    (hw : linkSum d a ≤ N) (k : ℕ) :
    tailLink (decodeBlocks d N a ha) k = linkVal d a k := by
  by_cases hk : N ≤ k
  · rw [tailLink_out _ hk, link_zero_after hd ha hw hk]
  · let u : Fin N := ⟨k, by omega⟩
    have htail := tailLink_succ (decodeBlocks d N a ha) u
    change tailLink (decodeBlocks d N a ha) k =
      linkVal d a k - linkVal d a (k+1) + tailLink (decodeBlocks d N a ha) (k+1) at htail
    rw [htail, dec_tail hd ha hw (k+1), Nat.sub_add_cancel (link_antitone hd ha (Nat.le_succ _))]
termination_by N-k

private lemma enc_dec {d N : ℕ} (hd : 1 ≤ d) {a : ℕ →₀ ℕ} (ha : linkOrdered d a)
    (hw : linkSum d a ≤ N) : encodeBlocks (decodeBlocks d N a ha) = a := by
  ext p
  let k := p / (d+1)
  let f := p % (d+1)
  have he : k*(d+1)+f = p := Nat.div_add_mod' p (d+1)
  have hf : f < d+1 := Nat.mod_lt p (by omega)
  by_cases hf0 : f = 0
  · rw [hf0, Nat.add_zero] at he
    rw [← he]; exact (enc_link _ k).trans (dec_tail hd ha hw k)
  · by_cases hk : k < N
    · let u : Fin N := ⟨k,hk⟩
      let j : Fin d := ⟨f-1, by omega⟩
      have hj : (j:ℕ)+1 = f := by dsimp [j];omega
      have h := enc_fold (decodeBlocks d N a ha) u j
      change encodeBlocks _ (k*(d+1) + (j.val+1)) = tailLink _ (k+1) +
        (a (k*(d+1)+(j.val+1)) - linkVal d a (k+1)) at h
      rw [hj,he,dec_tail hd ha hw] at h
      rw [h, Nat.add_sub_of_le (he ▸ (ha k f (by omega) (by omega)).2)]
    · have h0 := link_zero_after hd ha hw (Nat.le_of_not_gt hk)
      have hx := (ha k f (by omega) (by omega)).1
      rw [he,h0] at hx
      have hex : encodeBlocks (decodeBlocks d N a ha) p = 0 := by
        simp [encodeBlocks, blockEntry, show ¬p / (d+1) < N from hk]
      exact hex.trans (Nat.eq_zero_of_le_zero hx).symm

private lemma dec_enc {d N : ℕ} (b : Blocks N d) :
    decodeBlocks d N (encodeBlocks b) (enc_ordered b) = b := by
  funext k
  apply Subtype.ext
  apply Prod.ext
  · change linkVal d (encodeBlocks b) k.val - linkVal d (encodeBlocks b) (k.val+1) = _
    rw [enc_link,enc_link,tailLink_succ, Nat.add_sub_cancel]
  · funext j
    change encodeBlocks b (k.val*(d+1)+(j.val+1)) - linkVal d (encodeBlocks b) (k.val+1) = _
    rw [enc_fold,enc_link,Nat.add_sub_cancel_left]

private noncomputable def sumWeight {d N : ℕ} (b : Blocks N d) : Weight :=
  ∑ k : Fin N, linkBlockWeight ((k:ℕ)+1) (b k)

private lemma sumWeight_eq {d N : ℕ} (b : Blocks N d) : sumWeight b = degree 0 (blockTotal b) := by
  ext a
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> decide
  rcases ha with rfl | rfl <;> simp [sumWeight,linkBlockWeight,blockTotal]

private lemma block_card {d N w : ℕ} (hd : 1 ≤ d) (hw : w ≤ N) :
    Set.ncard {a : ℕ →₀ ℕ | linkOrdered d a ∧ linkSum d a = w} =
      Nat.card {b : Blocks N d // sumWeight b = degree 0 w} := by
  let E : {a : ℕ →₀ ℕ // linkOrdered d a ∧ linkSum d a = w} ≃
      {b : Blocks N d // sumWeight b = degree 0 w} := {
    toFun a := ⟨decodeBlocks d N a.1 a.2.1, by
      rw [sumWeight_eq, ← enc_weight, enc_dec hd a.2.1 (a.2.2.trans_le hw), a.2.2]⟩
    invFun b := ⟨encodeBlocks b.1, enc_ordered _, by
      have h := congrArg (fun e : Weight => e 1) (b.property)
      rw [sumWeight_eq, degree_one, degree_one] at h
      exact (enc_weight b.1).trans h⟩
    left_inv a := Subtype.ext (enc_dec hd a.2.1 (a.2.2.trans_le hw))
    right_inv b := Subtype.ext (dec_enc b.1) }
  rw [Set.ncard_ofPred]
  exact Nat.card_congr E

private def linkAxis : Unit ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim ..⟩

private noncomputable def projectLink : WeightSeries →ₐ[ℤ] PowerSeries ℤ :=
  MvPowerSeries.killCompl linkAxis

private lemma proj_X : projectLink (X (1 : Fin 2)) = PowerSeries.X :=
  MvPowerSeries.killCompl_X (e := linkAxis) ()

private lemma projected_coeff (F : WeightSeries) (w : ℕ) :
    PowerSeries.coeff w (projectLink F) = MvPowerSeries.coeff (degree 0 w) F := by
  change MvPowerSeries.coeff (Finsupp.single () w) (MvPowerSeries.killCompl linkAxis F) = _
  rw [MvPowerSeries.coeff_killCompl]
  rw [Finsupp.embDomain_single]
  simp [degree,linkAxis]
  rfl

private lemma product_blocks (d N : ℕ) :
    (∏ j : Fin N, (1 - X (1 : Fin 2) ^ (j.val+1)) ^ (d+1)) *
        weightEnum (@sumWeight d N) =
      ∏ j : Fin N, eulerMahonian WeightSeries d (X 1 ^ (j.val+1)) 1 := by
  unfold sumWeight
  rw [weightEnum_pi (fun (j : Fin N) (p : LocalBlock d) => linkBlockWeight (j.val+1) p)
    (fun j => finite_linkBlockWeight (Nat.succ_pos j.val)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => link_local_series _ d (Nat.succ_pos j.val)

private lemma prod_Icc_eq_fin {R : Type*} [CommMonoid R] (N : ℕ) (f : ℕ → R) :
    ∏ i ∈ Finset.Icc 1 N, f i = ∏ j : Fin N, f (j.val + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => f (i+1)) N]
  refine Finset.prod_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
  · intro a ha; have := Finset.mem_Icc.mp ha; apply Finset.mem_range.mpr;omega
  · intro a ha b hb h; have := Finset.mem_Icc.mp ha;have := Finset.mem_Icc.mp hb; omega
  · intro b hb; exact ⟨b+1, Finset.mem_Icc.mpr ⟨by omega, by simpa using hb⟩, by omega⟩
  · intro a ha; have := Finset.mem_Icc.mp ha; congr 1; omega

private lemma coeff_congr_le (N : ℕ) (A B C : PowerSeries ℤ)
    (h : ∀ w ≤ N, PowerSeries.coeff w B = PowerSeries.coeff w C) (n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (A * B) = PowerSeries.coeff n (A * C) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [h p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]
/-- **Generating function of Schmidt type $d$-fold partition diamonds.** Let $d \ge 1$. A Schmidt
type $d$-fold partition diamond is a finitely supported sequence $(a_p)_{p \ge 0}$ of natural
numbers such that $a_{k(d+1)} \ge a_{k(d+1)+f} \ge a_{(k+1)(d+1)}$ for all $k \ge 0$ and all
$f$ with $1 \le f \le d$; its weight is the sum of its links $a_{k(d+1)}$, $k \ge 0$. Let
$s_d(w)$ be the number of such diamonds of weight $w$, and let
$S_d(q) = \sum_{w \ge 0} s_d(w) q^w \in \mathbb{Z}[[q]]$. Then for all natural numbers $n \le N$,
the coefficient of $q^n$ in $S_d(q) \prod_{m=1}^{N} (1 - q^m)^{d+1}$ equals the coefficient of
$q^n$ in $\prod_{m=1}^{N} E_d(q^m, 1)$, where $E_d$ is the Euler–Mahonian polynomial.

Since every factor $E_d(q^m, 1)/(1 - q^m)^{d+1}$ with $m > N$ is $1$ modulo $q^{N+1}$, the
statement for all $N$ is equivalent to $S_d(q) = \prod_{m \ge 1} E_d(q^m, 1)/(1 - q^m)^{d+1}$.

Source: Matthias Beck and Kobe Wijesekera, *MacMahon's Double Vision: Partition Diamonds
Revisited*, INTEGERS 26 (2026), Article A13, Corollary 1 (`integers-2026-A13-cor-1`), quoting
Dockery-Jameson-Sellers-Wilson. -/
public theorem schmidtPartitionDiamond_genFun (d : ℕ) (hd : 1 ≤ d) (N n : ℕ)
    (hn : n ≤ N) :
    PowerSeries.coeff n
        ((∏ m ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ m) ^ (d + 1)) *
          PowerSeries.mk fun w => ((Set.ncard {a : ℕ →₀ ℕ |
            (∀ k f : ℕ, 1 ≤ f → f ≤ d →
              a (k * (d + 1) + f) ≤ a (k * (d + 1)) ∧
                a ((k + 1) * (d + 1)) ≤ a (k * (d + 1) + f)) ∧
            (a.support.filter fun p => p % (d + 1) = 0).sum a = w} : ℕ) : ℤ)) =
      PowerSeries.coeff n
        (∏ m ∈ Finset.Icc 1 N, eulerMahonian (PowerSeries ℤ) d (PowerSeries.X ^ m) 1) := by
  classical
  let S := PowerSeries.mk fun w => ((Set.ncard {a : ℕ →₀ ℕ |
    linkOrdered d a ∧ linkSum d a = w} : ℕ) : ℤ)
  let G := projectLink (weightEnum (@sumWeight d N))
  let A := ∏ j : Fin N, (1 - PowerSeries.X ^ (j.val + 1) : PowerSeries ℤ) ^ (d+1)
  have hweight : ∀ w ≤ N, PowerSeries.coeff w S = PowerSeries.coeff w G := by
    intro w hw
    dsimp only [S,G]
    have hf : FiniteWeightFibers (@sumWeight d N) :=
      finiteWeightFibers_pi (fun (j : Fin N) (p : LocalBlock d) => linkBlockWeight (j.val+1) p)
        (fun j => finite_linkBlockWeight (Nat.succ_pos j.val))
    rw [PowerSeries.coeff_mk, projected_coeff, coeff_weightEnum (@sumWeight d N) hf,
      block_card hd hw]
  have H := congrArg (fun F => projectLink F) (product_blocks d N)
  have hom_E (x y : WeightSeries) : projectLink (eulerMahonian WeightSeries d x y) =
      eulerMahonian (PowerSeries ℤ) d (projectLink x) (projectLink y) := by
    simp [eulerMahonian]
  simp only [map_mul, map_prod, map_pow, map_sub, map_one, proj_X, hom_E] at H
  change PowerSeries.coeff n ((∏ m ∈ Finset.Icc 1 N, (1-PowerSeries.X^m)^(d+1)) * S) = _
  rw [prod_Icc_eq_fin,prod_Icc_eq_fin]
  exact (coeff_congr_le N A S G hweight n hn).trans (congrArg (PowerSeries.coeff n) H)

end SchmidtBlocks

end

end MetaMathlibExt
