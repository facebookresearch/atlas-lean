/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
import MathlibExt.NumberTheory.UnitWeightedZeroSumOfDivPrime
import MathlibExt.NumberTheory.UnitWeightedZeroSumOfEvenUnits

/-!
# Halving consecutive unit-weighted zero-sum free sequences

For every `s : ℕ`, a sequence of length `2 ^ (s + 1) - 1` modulo `2 ^ (s + 1)` is
free of consecutive unit-weighted zero sums exactly when its only odd term is at the center
and the two halves, divided by two, are free of such sums modulo `2 ^ s`.

## References

- Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants of
  `ℤ_n`*, INTEGERS 24 (2024), Article A38, pp. 1–16, Theorems 3.1 and 6.8 and Lemmas 6.5 and 6.7.
  https://math.colgate.edu/~integers/y38/y38.pdf
- Florian Luca, *A generalization of a classical zero-sum problem*, Discrete Mathematics 307
  (2007), pp. 1672–1678 (the parity criterion cited as Lemma 6.5 in the preceding paper).
- Santanu Mondal, Krishnendu Paul and Shameek Paul, *On a different weighted zero-sum constant*,
  Discrete Mathematics 346 (2023), Article 113350, Theorem 1 and Lemma 5.
- Santanu Mondal, Krishnendu Paul and Shameek Paul, *Extremal sequences for a weighted zero-sum
  constant*, INTEGERS 22 (2022), Article A93, pp. 1–16, Theorem 5 (the analogous converse).
  https://math.colgate.edu/~integers/w93/w93.pdf
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The `ℕ`-indexed sequence `x` of length `L` in `ℤ_n` has no `U(n)`-weighted zero-sum
subsequence of consecutive terms. -/
local notation "NoConsecutiveUnitWeightedZeroSum" n:max L:max x:max =>
  ¬ ∃ s t : ℕ, s ≤ t ∧ t < L ∧ ∃ a : ℕ → ZMod n,
    (∀ i ∈ Finset.Icc s t, IsUnit (a i)) ∧ ∑ i ∈ Finset.Icc s t, a i * x i = 0

open Finset

private lemma sum_equivFin_indices {R : Type*} [AddCommMonoid R] (I : Finset ℕ) (f : ℕ → R) :
    ∑ j : Fin I.card, f (I.equivFin.symm j).val = ∑ j ∈ I, f j :=
  (I.equivFin.symm.sum_comp (fun j : I => f j.val)).trans (Finset.sum_coe_sort I f)

private lemma weighted_zero_sum_iff_fin {R : Type*} [CommRing R] (I : Finset ℕ) (x : ℕ → R) :
    (∃ a : ℕ → R, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0) ↔
      ∃ a : Fin I.card → R, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x (I.equivFin.symm i).val = 0 := by
  constructor
  · rintro ⟨a, ha, hs⟩
    exact ⟨fun i => a (I.equivFin.symm i).val, fun i => ha _ (I.equivFin.symm i).property,
      (sum_equivFin_indices I (fun i => a i * x i)).trans hs⟩
  · rintro ⟨a, ha, hs⟩
    let b (i : ℕ) := if h : i ∈ I then a (I.equivFin ⟨i, h⟩) else 1
    refine ⟨b, fun i hi => ?_, ?_⟩
    · simpa [b, hi] using ha (I.equivFin ⟨i, hi⟩)
    · rw [← sum_equivFin_indices I (fun i => b i * x i)]
      simpa [b] using hs

-- Multiplication by two identifies reduced zero sums with zero sums on the even terms.
private lemma halve_weighted_zero_sum_iff {n m : ℕ} [NeZero m] (hn : n = 2 * m)
    (I : Finset ℕ) (x : ℕ → ZMod n) (hx : ∀ i ∈ I, Even (x i).val) :
    (∃ a : ℕ → ZMod n, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0) ↔
      ∃ a : ℕ → ZMod m, (∀ i ∈ I, IsUnit (a i)) ∧
        ∑ i ∈ I, a i * (((x i).val / 2 : ℕ) : ZMod m) = 0 := by
  subst n
  let z (i : ℕ) : ZMod (2 * m) := ((x i).val / 2 : ℕ)
  let f := ZMod.castHom (dvd_mul_left m 2) (ZMod m)
  have hxz : ∀ i ∈ I, (2 : ZMod (2 * m)) * z i = x i := by
    intro i hi
    have hval : 2 * ((x i).val / 2) = (x i).val := by
      obtain ⟨k, hk⟩ := hx i hi
      omega
    simpa only [z, Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val] using
      congrArg (fun k : ℕ => (k : ZMod (2 * m))) hval
  constructor
  · rintro ⟨a, ha, hsum⟩
    refine ⟨fun i => f (a i), fun i hi => (ha i hi).map f, ?_⟩
    let w := ∑ i ∈ I, a i * z i
    have hw : (2 : ZMod (2 * m)) * w = 0 := by
      dsimp only [w]
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans hsum
      rw [mul_left_comm, hxz i hi]
    have hcast : ((2 * w.val : ℕ) : ZMod (2 * m)) = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val] using hw
    have hdvd : m ∣ w.val :=
      Nat.dvd_of_mul_dvd_mul_left zero_lt_two ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
    have hred : f w = 0 := calc
      f w = (w.val : ZMod m) := by rw [← map_natCast f, ZMod.natCast_zmod_val]
      _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa only [w, map_sum, map_mul, z, map_natCast] using hred
  · intro h
    have hsmall := (weighted_zero_sum_iff_fin I _).mp h
    obtain ⟨b, hb, hsum⟩ := unitWeightedZeroSum_of_div_prime Nat.prime_two
      (fun i => z (I.equivFin.symm i).val) (by simpa only [z, map_natCast] using hsmall)
    refine (weighted_zero_sum_iff_fin I x).mpr ⟨b, hb, ?_⟩
    exact (Finset.sum_congr rfl fun i _ =>
      congrArg (b i * ·) (hxz _ (I.equivFin.symm i).property).symm).trans hsum

private lemma sum_shifted_interval {R : Type*} [AddCommMonoid R] (f : ℕ → R) (b i j : ℕ) :
    ∑ k ∈ Icc (b + i) (b + j), f k = ∑ k ∈ Icc i j, f (b + k) := by
  rw [← Finset.image_add_left_Icc]
  exact Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h

-- The ordinary consecutive sum theorem provides unit weights all equal to one.
private lemma exists_zero_sum_in_window (m : ℕ) [NeZero m] (y : ℕ → ZMod m) (b : ℕ) :
    ∃ i j : ℕ, b ≤ i ∧ i ≤ j ∧ j < b + m ∧ ∑ k ∈ Icc i j, y k = 0 := by
  have h := (consecutive_constant_eq_card (ZMod m)).1
  rw [ZMod.card] at h
  obtain ⟨i, j, hij, a, ha, hsum⟩ := h.2 (fun k => y (b + k.val))
  have hOne : ∑ k ∈ Icc i j, y (b + k.val) = 0 := by
    refine (Finset.sum_congr rfl fun k hk => ?_).trans hsum
    rw [Set.mem_singleton_iff.mp (ha k hk), one_zsmul]
  refine ⟨b + i.val, b + j.val, by omega, by exact Nat.add_le_add_left hij b,
    Nat.add_lt_add_left j.isLt b, ?_⟩
  rw [sum_shifted_interval, ← Fin.map_valEmbedding_Icc, Finset.sum_map]
  exact hOne

-- If two odd entries exist, the interval from the first chosen odd entry to the next has two units.
private lemma odd_indices_eq {s : ℕ} {x : ℕ → ZMod (2 ^ (s + 1))} {L : ℕ}
    (hfree : ¬ ∃ i j : ℕ, i ≤ j ∧ j < L ∧ ∃ a : ℕ → ZMod (2 ^ (s + 1)),
      (∀ k ∈ Icc i j, IsUnit (a k)) ∧ ∑ k ∈ Icc i j, a k * x k = 0)
    {i j : ℕ} (hi : i < L) (hj : j < L) (hoi : Odd (x i).val) (hoj : Odd (x j).val) : i = j := by
  classical
  have no_pair (p q : ℕ) (hpq : p < q) (hq : q < L)
      (hop : Odd (x p).val) (hoq : Odd (x q).val) : False := by
    have hnext : ∃ k, p < k ∧ k < L ∧ Odd (x k).val := ⟨q, hpq, hq, hoq⟩
    let t := Nat.find hnext
    obtain ⟨hpt, htL, hot⟩ := Nat.find_spec hnext
    let I := Icc p t
    let xFin (k : Fin I.card) := x (I.equivFin.symm k).val
    have hu (k : ℕ) : IsUnit (x k) ↔ Odd (x k).val := by
      simpa only [ZMod.natCast_zmod_val, ← even_iff_two_dvd, Nat.not_even_iff_odd] using
        (ZMod.isUnit_natCast_iff_not_dvd_pow (a := (x k).val) Nat.prime_two (Nat.succ_pos s))
    have hmem (k : ℕ) : k ∈ I.filter (fun z => IsUnit (x z)) ↔ k ∈ ({p, t} : Finset ℕ) := by
      simp only [I, mem_filter, mem_Icc, hu, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨hpk, hkt⟩, hok⟩
        by_cases heq : k = p
        · exact Or.inl heq
        · exact Or.inr (le_antisymm hkt (Nat.find_min' hnext ⟨by omega, by omega, hok⟩))
      · rintro (rfl | rfl)
        · exact ⟨⟨le_rfl, hpt.le⟩, hop⟩
        · exact ⟨⟨hpt.le, le_rfl⟩, hot⟩
    have hcard : (univ.filter fun k => IsUnit (xFin k)).card = 2 := by
      calc
        _ = (I.filter fun k => IsUnit (x k)).card := by
          apply Finset.card_bij (fun k _ => (I.equivFin.symm k).val)
          · intro k hk
            exact mem_filter.mpr ⟨(I.equivFin.symm k).property, (mem_filter.mp hk).2⟩
          · intro k _ l _ hkl
            exact I.equivFin.symm.injective (Subtype.ext hkl)
          · intro k hk
            obtain ⟨hk, huk⟩ := mem_filter.mp hk
            exact ⟨I.equivFin ⟨k, hk⟩, by simp [xFin, huk], by simp⟩
        _ = 2 := by rw [Finset.ext hmem, card_pair hpt.ne]
    obtain ⟨a, ha, hsum⟩ := unitWeightedZeroSum_of_even_units xFin
      (by rw [hcard]; decide) (by rw [hcard]; decide)
    obtain ⟨b, hb, hbsum⟩ := (weighted_zero_sum_iff_fin I x).mpr ⟨a, ha, hsum⟩
    exact hfree ⟨p, t, hpt.le, htL, b, hb, hbsum⟩
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (no_pair i j hij hj hoi hoj).elim
  · exact hij
  · exact (no_pair j i hij hi hoj hoi).elim

-- Reduction modulo two detects the contribution of the only odd term in an interval.
private lemma no_weighted_zero_sum_of_unique_odd {s i j c : ℕ} (x : ℕ → ZMod (2 ^ (s + 1)))
    (hc : c ∈ Icc i j) (hodd : Odd (x c).val)
    (heven : ∀ k ∈ Icc i j, k ≠ c → Even (x k).val) :
    ¬ ∃ a : ℕ → ZMod (2 ^ (s + 1)), (∀ k ∈ Icc i j, IsUnit (a k)) ∧
      ∑ k ∈ Icc i j, a k * x k = 0 := by
  rintro ⟨a, ha, hsum⟩
  let f := ZMod.castHom (show 2 ∣ 2 ^ (s + 1) from dvd_pow_self _ (Nat.succ_ne_zero s)) (ZMod 2)
  have hf (z : ZMod (2 ^ (s + 1))) : f z = (z.val : ZMod 2) := by
    rw [← map_natCast f, ZMod.natCast_zmod_val]
  have hsum' := congrArg f hsum
  simp only [map_sum, map_mul, map_zero] at hsum'
  rw [Finset.sum_eq_single_of_mem c hc] at hsum'
  · rw [hf (x c), hodd.natCast_zmod_two, mul_one] at hsum'
    exact ((ha c hc).map f).ne_zero hsum'
  · intro k hk hkc
    rw [hf (x k), (heven k hk hkc).natCast_zmod_two, mul_zero]

/-- **Halving consecutive unit-weighted zero-sum free sequences modulo a power of two.** Let
$s \ge 0$, $n = 2^{s+1}$ and $n' = 2^s$. Say that a sequence $y_1, \dots, y_L$ in $\mathbb{Z}_m$ has
no consecutive unit-weighted zero-sum if there are no indices $1 \le i \le j \le L$ and units
$a_i, \dots, a_j$ of $\mathbb{Z}_m$ with $a_i y_i + \dots + a_j y_j = 0$. For a sequence
$x_1, \dots, x_{n-1}$ in $\mathbb{Z}_n$, let $r_l \in \{0, \dots, n - 1\}$ be the representative of
$x_l$ and let $\bar x_l \in \mathbb{Z}_{n'}$ be the residue of $\lfloor r_l / 2 \rfloor$. Then
$x_1, \dots, x_{n-1}$ has no consecutive unit-weighted zero-sum if and only if $r_l$ is even for
every $l \ne n'$, $r_{n'}$ is odd, and neither of the sequences $\bar x_1, \dots, \bar x_{n'-1}$
and $\bar x_{n'+1}, \dots, \bar x_{n-1}$ in $\mathbb{Z}_{n'}$ has a consecutive unit-weighted
zero-sum.

Write $U(n)$ for the unit group of $\mathbb{Z}_n$ and $C_{U(n)}(n)$ for the least positive $k$ such
that every sequence of length $k$ in $\mathbb{Z}_n$ has a consecutive unit-weighted zero-sum.
The separate wanted statement `MetaMathlibExt.unit_weighted_zero_sum_constants` would give
$C_{U(n)}(n) = 2^{\Omega(n)} = n$ in this case; that identity is not proved here. With that
identity, the sequences on the left are the $C$-extremal sequences for $U(n)$: those of length
$C_{U(n)}(n) - 1$ with no consecutive unit-weighted zero-sum.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 6.8 (`integers-2024-A38-thm-6-8`). -/
public theorem cExtremal_iff_halves (s : ℕ) (x : ℕ → ZMod (2 ^ (s + 1))) :
    (NoConsecutiveUnitWeightedZeroSum (2 ^ (s + 1)) (2 ^ (s + 1) - 1) x) ↔
      (∀ j < 2 ^ (s + 1) - 1, j ≠ 2 ^ s - 1 → Even (x j).val) ∧ Odd (x (2 ^ s - 1)).val ∧
        (NoConsecutiveUnitWeightedZeroSum (2 ^ s) (2 ^ s - 1)
          (fun j => (((x j).val / 2 : ℕ) : ZMod (2 ^ s)))) ∧
        (NoConsecutiveUnitWeightedZeroSum (2 ^ s) (2 ^ s - 1)
          (fun j => (((x (2 ^ s + j)).val / 2 : ℕ) : ZMod (2 ^ s)))) := by
  let m := 2 ^ s
  let n := 2 ^ (s + 1)
  have hn : n = 2 * m := pow_succ' 2 s
  have hm : 0 < m := pow_pos (by decide) _
  have : NeZero m := ⟨hm.ne'⟩
  let y (i : ℕ) : ZMod m := ((x i).val / 2 : ℕ)
  change (NoConsecutiveUnitWeightedZeroSum n (n - 1) x) ↔
    (∀ j < n - 1, j ≠ m - 1 → Even (x j).val) ∧ Odd (x (m - 1)).val ∧
      (NoConsecutiveUnitWeightedZeroSum m (m - 1) y) ∧
      (NoConsecutiveUnitWeightedZeroSum m (m - 1) (fun j => y (m + j)))
  constructor
  · intro hfree
    -- Both windows of length `m` touch the center; each must contain an odd entry.
    have odd_in_window (b : ℕ) (hb : b + m ≤ n - 1) : ∃ k, b ≤ k ∧ k < b + m ∧ Odd (x k).val := by
      by_contra! h
      obtain ⟨i, j, hbi, hij, hj, hs⟩ := exists_zero_sum_in_window m y b
      have heven : ∀ k ∈ Icc i j, Even (x k).val := by
        intro k hk
        obtain ⟨hik, hkj⟩ := mem_Icc.mp hk
        exact h k (hbi.trans hik) (hkj.trans_lt hj)
      obtain ⟨a, ha, hsum⟩ := (halve_weighted_zero_sum_iff hn _ x heven).mpr
        ⟨fun _ => 1, fun _ _ => isUnit_one, by simpa only [one_mul] using hs⟩
      exact hfree ⟨i, j, hij, by omega, a, ha, hsum⟩
    obtain ⟨i, _, hi, hoi⟩ := odd_in_window 0 (by omega)
    obtain ⟨j, hj, hj', hoj⟩ := odd_in_window (m - 1) (by omega)
    have hij := odd_indices_eq hfree (by omega : i < n - 1) (by omega : j < n - 1) hoi hoj
    have hic : i = m - 1 := by omega
    have hc : Odd (x (m - 1)).val := hic ▸ hoi
    have heven (k : ℕ) (hk : k < n - 1) (hkc : k ≠ m - 1) : Even (x k).val :=
      Nat.not_odd_iff_even.mp fun hok => hkc (odd_indices_eq hfree hk (by omega) hok hc)
    refine ⟨heven, hc, ?_, ?_⟩
    · rintro ⟨i, j, hij, hj, a, ha, hsum⟩
      have hI : ∀ k ∈ Icc i j, Even (x k).val := fun k hk =>
        have := (mem_Icc.mp hk).2
        heven k (by omega) (by omega)
      obtain ⟨b, hb, hsum⟩ := (halve_weighted_zero_sum_iff hn _ x hI).mpr ⟨a, ha, hsum⟩
      exact hfree ⟨i, j, hij, by omega, b, hb, hsum⟩
    · rintro ⟨i, j, hij, hj, a, ha, hsum⟩
      have hI : ∀ k ∈ Icc (m + i) (m + j), Even (x k).val := fun k hk =>
        have := mem_Icc.mp hk
        heven k (by omega) (by omega)
      have hshift : ∃ a : ℕ → ZMod m, (∀ k ∈ Icc (m + i) (m + j), IsUnit (a k)) ∧
          ∑ k ∈ Icc (m + i) (m + j), a k * y k = 0 := by
        refine ⟨fun k => a (k - m), fun k hk => ha _ (mem_Icc.mpr ?_), ?_⟩
        · have := mem_Icc.mp hk
          omega
        · rw [sum_shifted_interval]
          simpa only [Nat.add_sub_cancel_left] using hsum
      obtain ⟨b, hb, hsum⟩ := (halve_weighted_zero_sum_iff hn _ x hI).mpr hshift
      exact hfree ⟨m + i, m + j, by omega, by omega, b, hb, hsum⟩
  · rintro ⟨heven, hc, hleft, hright⟩ ⟨i, j, hij, hj, a, ha, hsum⟩
    by_cases hcenter : m - 1 ∈ Icc i j
    · exact no_weighted_zero_sum_of_unique_odd x hcenter hc
        (fun k hk => heven k ((mem_Icc.mp hk).2.trans_lt hj)) ⟨a, ha, hsum⟩
    have hI : ∀ k ∈ Icc i j, Even (x k).val := by
      intro k hk
      exact heven k ((mem_Icc.mp hk).2.trans_lt hj) (fun heq => hcenter (heq ▸ hk))
    obtain ⟨b, hb, hsum⟩ := (halve_weighted_zero_sum_iff hn _ x hI).mp ⟨a, ha, hsum⟩
    by_cases hlt : j < m - 1
    · exact hleft ⟨i, j, hij, hlt, b, hb, hsum⟩
    · have hmi : m ≤ i := by
        simp only [mem_Icc, not_and] at hcenter
        omega
      refine hright ⟨i - m, j - m, by omega, by omega, fun k => b (m + k), ?_, ?_⟩
      · intro k hk
        have := mem_Icc.mp hk
        exact hb _ (mem_Icc.mpr (by omega))
      · rw [← sum_shifted_interval (fun k => b k * y k),
          show m + (i - m) = i by omega, show m + (j - m) = j by omega]
        exact hsum

end MetaMathlibExt
