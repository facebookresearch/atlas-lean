/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.SchreierParentDBinomial
public import MathlibExt.Combinatorics.Enumerative.SchreierSparseCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Basic

/-!
# Fibonacci values and a recurrence for Schreier sets avoiding multiples

Erasing the mandatory largest element splits the Schreier sets avoiding multiples of `u` by
cardinality: one with `k + 1` elements keeps `k` of the non-multiples that lie strictly between
`k` and that largest element, and there are `n - 1 - k + k / u` of those. Summing the binomial
coefficients gives a closed formula for `|D_{u,n}|`.

For `n ≤ 2u - 1` only the strata with `k < u` contribute, and there `k / u = 0`, so the formula
collapses to the Fibonacci sum `∑ k, (n - 1 - k).choose k`. For `n ≥ 2u` the `u`-th forward
difference of `x ↦ x.choose k` lowers both indices by `u` (`fwdDiff_iter_choose`), which turns the
alternating sum of the strata of `|D_{u,n-i}|` into the strata of `|D_{u,n-2u+1}|`, reindexed by
`k - u`; the strata with `k < u` cancel.

## References

* Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
  Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
  [Article A53](https://math.colgate.edu/~integers/aa53/aa53.pdf), pp. 1–24,
  Theorem 3 (statement p. 5, proof pp. 18–19).

The proof of Theorem 3 here is independent of the paper's Proposition 3: it counts the sets by
size directly, then differences the binomial strata. For Proposition 3 (p. 15), we instead use
that independently proved recurrence and its Fibonacci initial values. The parent subsequence
has the same initial values, and its alternating recurrence follows by iterating the shift
identity for its forward difference.
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.SchreierTypeSetsWanted

@[expose] public section

/-- **First non-multiples of an integer.** For natural numbers $u$ and $n$, $G_{u,n}$ is the set of
positive integers $k \le un$ with $u \nmid k$ such that at most $n$ of the integers in $[1, k]$
are not divisible by $u$. For $u \ge 1$ the bound $k \le un$ is automatic, and $G_{u,n}$ is the
set of the first $n$ positive integers not divisible by $u$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 1 (definition of `G_{u,n}`). -/
def firstNonMultiples (u n : ℕ) : Finset ℕ :=
  (Finset.range (u * n + 1)).filter fun k =>
    0 < k ∧ ¬ u ∣ k ∧ ((Finset.Icc 1 k).filter fun j => ¬ u ∣ j).card ≤ n

/-- **Schreier sets avoiding multiples.** For natural numbers $u$ and $n$, let $G_{u,n}$ be the
set of the first $n$ positive integers not divisible by $u$ (taken to be empty when $u = 0$), and
call a finite set $F$ of natural numbers Schreier when every element of $F$ is at least $|F|$.
Then $|D_{u,n}|$ is the number of Schreier sets $F \subseteq G_{u,n}$ with
$\lfloor (un - 1)/(u - 1) \rfloor \in F$.

For $u \le 1$ or $n = 0$ the set $G_{u,n}$ is empty and the count is $0$; otherwise $un - 1$ and
$u - 1$ are positive, so the natural-number subtraction and floor division agree with the real
expression.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Section 1 (definition of `D_{u,n}`). -/
def schreierAvoidingMultiplesCount (u n : ℕ) : ℕ :=
  ((firstNonMultiples u n).powerset.filter fun F =>
    (u * n - 1) / (u - 1) ∈ F ∧ IsSchreier F).card

open Finset

/-- The positive non-multiples of `u` that are at most `x`. -/
private def nonMultiplesUpTo (u x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun j => ¬ u ∣ j

private theorem mem_nonMultiplesUpTo {u x j : ℕ} :
    j ∈ nonMultiplesUpTo u x ↔ 0 < j ∧ j ≤ x ∧ ¬ u ∣ j := by
  simp only [nonMultiplesUpTo, mem_filter, mem_Icc]
  tauto

private theorem nonMultiplesUpTo_subset {u x y : ℕ} (h : x ≤ y) :
    nonMultiplesUpTo u x ⊆ nonMultiplesUpTo u y := fun j hj => by
  rw [mem_nonMultiplesUpTo] at hj ⊢
  exact ⟨hj.1, hj.2.1.trans h, hj.2.2⟩

/-- There are `x - x / u` positive non-multiples of `u` up to `x`. -/
private theorem card_nonMultiplesUpTo (u x : ℕ) :
    (nonMultiplesUpTo u x).card = x - x / u := by
  induction x with
  | zero => simp [nonMultiplesUpTo]
  | succ x ih =>
    have hins : Icc 1 (x + 1) = insert (x + 1) (Icc 1 x) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnot : (x + 1) ∉ (Icc 1 x).filter fun j => ¬ u ∣ j := fun h => by
      have := (mem_Icc.mp (mem_filter.mp h).1).2; omega
    have hdiv : x / u ≤ x := Nat.div_le_self x u
    rw [nonMultiplesUpTo] at ih ⊢
    rw [hins, filter_insert]
    split_ifs with hd
    · have h1 : (x + 1) / u = x / u + 1 := Nat.succ_div_of_dvd hd
      rw [ih]
      omega
    · have h1 : (x + 1) / u = x / u := Nat.succ_div_of_not_dvd hd
      rw [card_insert_of_notMem hnot, ih]
      omega

/-- `(u * n - 1) / (u - 1)` is the `n`-th positive integer that `u` does not divide: it is
positive, no multiple of `u`, at least `n`, and exactly `n` positive non-multiples of `u` are at
most it. -/
private theorem floorSpec {u n : ℕ} (hu : 2 ≤ u) (hn : 1 ≤ n) :
    0 < (u * n - 1) / (u - 1) ∧ ¬ u ∣ (u * n - 1) / (u - 1) ∧
      n ≤ (u * n - 1) / (u - 1) ∧
      (u * n - 1) / (u - 1) - ((u * n - 1) / (u - 1)) / u = n := by
  obtain ⟨d, rfl⟩ : ∃ d, u = d + 1 := ⟨u - 1, by omega⟩
  have hd : 0 < d := by omega
  obtain ⟨q, r, hr1, hrd, hn'⟩ : ∃ q r, 1 ≤ r ∧ r ≤ d ∧ n = d * q + r := by
    refine ⟨(n - 1) / d, (n - 1) % d + 1, by omega, ?_, ?_⟩
    · have := Nat.mod_lt (n - 1) hd; omega
    · have := Nat.div_add_mod (n - 1) d; omega
  have hexp : (d + 1) * q = d * q + q := by ring
  have hm : ((d + 1) * n - 1) / (d + 1 - 1) = (d + 1) * q + r := by
    have h1 : (d + 1) * n = d * ((d + 1) * q + r) + r := by rw [hn']; ring
    have h2 : (d + 1) * n - 1 = d * ((d + 1) * q + r) + (r - 1) := by omega
    rw [show d + 1 - 1 = d from rfl, h2, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
  have hdiv : ((d + 1) * q + r) / (d + 1) = q := by
    rw [Nat.mul_add_div (by omega : 0 < d + 1), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hnd : ¬ (d + 1) ∣ ((d + 1) * q + r) := fun hdvd => by
    have h3 : (d + 1) ∣ r := (Nat.dvd_add_right (Dvd.intro q rfl)).mp hdvd
    have := Nat.le_of_dvd (by omega) h3
    omega
  rw [hm, hdiv]
  exact ⟨by omega, hnd, by omega, by omega⟩

/-- For `u ≥ 2` and `n ≥ 1` the first `n` positive non-multiples of `u` are exactly the positive
non-multiples of `u` up to the `n`-th one. -/
private theorem firstNonMultiples_eq {u n : ℕ} (hu : 2 ≤ u) (hn : 1 ≤ n) :
    firstNonMultiples u n = nonMultiplesUpTo u ((u * n - 1) / (u - 1)) := by
  obtain ⟨hm0, hmdvd, hmn, hmrank⟩ := floorSpec hu hn
  set m := (u * n - 1) / (u - 1) with hmdef
  have hmle : m ≤ u * n := by
    rw [hmdef]
    exact (Nat.div_le_self _ _).trans (by omega)
  ext k
  simp only [firstNonMultiples, mem_filter, mem_range, mem_nonMultiplesUpTo]
  constructor
  · rintro ⟨-, hk0, hkd, hrank⟩
    refine ⟨hk0, ?_, hkd⟩
    by_contra hlt
    have hsub : insert k (nonMultiplesUpTo u m) ⊆ nonMultiplesUpTo u k :=
      insert_subset (mem_nonMultiplesUpTo.mpr ⟨hk0, le_rfl, hkd⟩)
        (nonMultiplesUpTo_subset (by omega))
    have hnot : k ∉ nonMultiplesUpTo u m := fun h =>
      absurd (mem_nonMultiplesUpTo.mp h).2.1 (by omega)
    have := card_le_card hsub
    rw [card_insert_of_notMem hnot, card_nonMultiplesUpTo, card_nonMultiplesUpTo] at this
    change ((Icc 1 k).filter fun j => ¬ u ∣ j).card ≤ n at hrank
    rw [← nonMultiplesUpTo, card_nonMultiplesUpTo] at hrank
    omega
  · rintro ⟨hk0, hkm, hkd⟩
    refine ⟨by omega, hk0, hkd, ?_⟩
    rw [← nonMultiplesUpTo]
    calc (nonMultiplesUpTo u k).card ≤ (nonMultiplesUpTo u m).card :=
          card_le_card (nonMultiplesUpTo_subset hkm)
      _ = n := by rw [card_nonMultiplesUpTo]; omega

/-- **Counting the sets by size.** Erasing the mandatory largest element leaves `k` of the
`n - 1 - k + k / u` non-multiples of `u` that are greater than `k` and smaller than it. -/
private theorem count_eq_sum {u n : ℕ} (hu : 2 ≤ u) (hn : 1 ≤ n) :
    schreierAvoidingMultiplesCount u n =
      ∑ k ∈ range n, (n - 1 - k + k / u).choose k := by
  obtain ⟨hm0, hmdvd, hmn, hmrank⟩ := floorSpec hu hn
  have hGeq : firstNonMultiples u n = nonMultiplesUpTo u ((u * n - 1) / (u - 1)) :=
    firstNonMultiples_eq hu hn
  set m := (u * n - 1) / (u - 1) with hmdef
  have hcardG : (firstNonMultiples u n).card = n := by
    rw [hGeq, card_nonMultiplesUpTo]; omega
  have hmG : m ∈ firstNonMultiples u n := by
    rw [hGeq, mem_nonMultiplesUpTo]; exact ⟨hm0, le_rfl, hmdvd⟩
  -- the largest element is a non-multiple, so dropping it drops exactly one of them
  have hpred : m - 1 - (m - 1) / u = n - 1 := by
    have hstep : nonMultiplesUpTo u m = insert m (nonMultiplesUpTo u (m - 1)) := by
      ext x
      simp only [mem_nonMultiplesUpTo, mem_insert]
      constructor
      · rintro ⟨hx0, hxm, hxd⟩
        rcases eq_or_lt_of_le hxm with rfl | h
        · exact Or.inl rfl
        · exact Or.inr ⟨hx0, by omega, hxd⟩
      · rintro (rfl | ⟨hx0, hxm, hxd⟩)
        · exact ⟨hm0, le_rfl, hmdvd⟩
        · exact ⟨hx0, by omega, hxd⟩
    have hnotm : m ∉ nonMultiplesUpTo u (m - 1) := fun h =>
      absurd (mem_nonMultiplesUpTo.mp h).2.1 (by omega)
    have hc := congrArg Finset.card hstep
    rw [card_insert_of_notMem hnotm, card_nonMultiplesUpTo, card_nonMultiplesUpTo] at hc
    omega
  rw [schreierAvoidingMultiplesCount]
  have hmaps : ∀ F ∈ (firstNonMultiples u n).powerset.filter
      (fun F => m ∈ F ∧ IsSchreier F), F.card - 1 ∈ range n := by
    intro F hF
    obtain ⟨hsub, hmem, -⟩ := mem_filter.mp hF
    have h1 : F.card ≤ n := hcardG ▸ card_le_card (mem_powerset.mp hsub)
    have h2 : 1 ≤ F.card := card_pos.mpr ⟨m, hmem⟩
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k < n := mem_range.mp hk
  set P := nonMultiplesUpTo u (m - 1) \ nonMultiplesUpTo u k with hPdef
  have hmemP : ∀ x, x ∈ P ↔ 0 < x ∧ x ≤ m - 1 ∧ ¬ u ∣ x ∧ k < x := by
    intro x
    simp only [hPdef, mem_sdiff, mem_nonMultiplesUpTo]
    constructor
    · rintro ⟨⟨hx0, hxm, hxd⟩, hne⟩
      refine ⟨hx0, hxm, hxd, ?_⟩
      by_contra h
      exact hne ⟨hx0, by omega, hxd⟩
    · rintro ⟨hx0, hxm, hxd, hkx⟩
      exact ⟨⟨hx0, hxm, hxd⟩, fun h => absurd h.2.1 (by omega)⟩
  have hcardP : P.card = n - 1 - k + k / u := by
    have hsum := card_sdiff_add_card_eq_card
      (nonMultiplesUpTo_subset (show k ≤ m - 1 by omega) (u := u))
    rw [← hPdef, card_nonMultiplesUpTo, card_nonMultiplesUpTo] at hsum
    have hdk : k / u ≤ k := Nat.div_le_self k u
    omega
  rw [← hcardP, ← card_powersetCard]
  apply card_nbij' (fun F => F.erase m) (insert m)
  · intro F hF
    simp only [Finset.mem_coe] at hF ⊢
    obtain ⟨hF1, hck⟩ := mem_filter.mp hF
    obtain ⟨hsub, hmem, hSch⟩ := mem_filter.mp hF1
    have hcard : F.card = k + 1 := by
      have : 1 ≤ F.card := card_pos.mpr ⟨m, hmem⟩
      omega
    rw [mem_powersetCard]
    refine ⟨fun x hx => ?_, by rw [card_erase_of_mem hmem, hcard]; omega⟩
    obtain ⟨hne, hxF⟩ := mem_erase.mp hx
    have hxG := (mem_powerset.mp hsub) hxF
    rw [hGeq, mem_nonMultiplesUpTo] at hxG
    have hge : F.card ≤ x := hSch x hxF
    exact (hmemP x).mpr ⟨hxG.1, by omega, hxG.2.2, by omega⟩
  · intro G hGm
    simp only [Finset.mem_coe] at hGm ⊢
    obtain ⟨hGsub, hGcard⟩ := mem_powersetCard.mp hGm
    have hmnotG : m ∉ G := fun h => absurd ((hmemP m).mp (hGsub h)).2.1 (by omega)
    have hcard : (insert m G).card = k + 1 := by rw [card_insert_of_notMem hmnotG, hGcard]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun x hx => ?_,
      mem_insert_self _ _, fun x hx => ?_⟩, by omega⟩
    · rcases mem_insert.mp hx with rfl | hx
      · exact hmG
      · have hxP := (hmemP x).mp (hGsub hx)
        rw [hGeq, mem_nonMultiplesUpTo]
        exact ⟨hxP.1, by omega, hxP.2.2.1⟩
    · rw [hcard]
      rcases mem_insert.mp hx with rfl | hx
      · omega
      · exact ((hmemP x).mp (hGsub hx)).2.2.2
  · intro F hF
    simp only [Finset.mem_coe] at hF
    exact insert_erase (mem_filter.mp (mem_filter.mp hF).1).2.1
  · intro G hGm
    simp only [Finset.mem_coe] at hGm
    refine erase_insert fun h => ?_
    exact absurd ((hmemP m).mp ((mem_powersetCard.mp hGm).1 h)).2.1 (by omega)

/-- Beyond `k = n - 1` the strata are empty. -/
private theorem term_eq_zero {u n k : ℕ} (hu : 2 ≤ u) (hn : 1 ≤ n) (hk : n ≤ k) :
    (n - 1 - k + k / u).choose k = 0 := by
  have h2 : k / u ≤ k / 2 := Nat.div_le_div_left hu (by omega)
  rw [show n - 1 - k = 0 by omega]
  exact Nat.choose_eq_zero_of_lt (by omega)

private theorem count_eq_sum_range {u n N : ℕ} (hu : 2 ≤ u) (hn : 1 ≤ n) (hN : n ≤ N) :
    schreierAvoidingMultiplesCount u n =
      ∑ k ∈ range N, (n - 1 - k + k / u).choose k := by
  rw [count_eq_sum hu hn]
  refine sum_subset (fun x hx => mem_range.mpr ((mem_range.mp hx).trans_le hN))
    fun k _ hk => ?_
  exact term_eq_zero hu hn (by simpa using hk)

/-- The classical Fibonacci sum of binomial coefficients along an antidiagonal. -/
private theorem sum_choose_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range n, (n - 1 - k).choose k = Nat.fib n := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have h := sum_range_reflect (fun i => i.choose (p - i)) (p + 1)
  rw [Nat.fib_succ_eq_sum_choose,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => a.choose b) p, ← h]
  refine sum_congr rfl fun j hj => ?_
  have hjp : j ≤ p := by have := mem_range.mp hj; omega
  rw [show p - (p + 1 - 1 - j) = j by omega]

/-- The `u`-th forward difference of `x ↦ x.choose k` lowers both indices by `u`, and vanishes
when `k < u`. -/
private theorem fwdDiff_iter_choose_eval (u k W : ℕ) :
    (fwdDiff (1 : ℕ))^[u] (fun x : ℕ => (x.choose k : ℤ)) W =
      if u ≤ k then (W.choose (k - u) : ℤ) else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, k = u + j := ⟨k - u, by omega⟩
    rw [fwdDiff_iter_choose (R := ℤ) j u]
    simp only [Nat.add_sub_cancel_left]
  · obtain ⟨t, rfl⟩ : ∃ t, u = t + (k + 1) := ⟨u - k - 1, by omega⟩
    have h0 : (fwdDiff (1 : ℕ))^[k] (fun x : ℕ => (x.choose k : ℤ)) = fun _ => (1 : ℤ) := by
      simpa using fwdDiff_iter_choose (R := ℤ) 0 k
    have h1 : (fwdDiff (1 : ℕ))^[k + 1] (fun x : ℕ => (x.choose k : ℤ)) = fun _ => (0 : ℤ) := by
      rw [Function.iterate_succ_apply', h0, fwdDiff_const]
    rw [Function.iterate_add_apply, h1,
      Function.iterate_fixed (fwdDiff_const (M := ℕ) (1 : ℕ) (0 : ℤ))]

/-- The alternating sum over `i ≤ u` of `(W + (u - i)).choose k` is the `u`-th forward
difference of `x ↦ x.choose k` at `W`. -/
private theorem alt_sum_choose (u k W : ℕ) :
    ∑ i ∈ range (u + 1),
        (-1 : ℤ) ^ i * (u.choose i : ℤ) * ((W + (u - i)).choose k : ℤ) =
      if u ≤ k then (W.choose (k - u) : ℤ) else 0 := by
  rw [← fwdDiff_iter_choose_eval u k W, fwdDiff_iter_eq_sum_shift,
    ← sum_range_reflect (fun i => ((-1 : ℤ) ^ (u - i) * (u.choose i : ℤ)) •
      ((W + i • (1 : ℕ)).choose k : ℤ)) (u + 1)]
  refine sum_congr rfl fun i hi => ?_
  have hiu : i ≤ u := by have := mem_range.mp hi; omega
  simp only [Nat.add_sub_cancel, smul_eq_mul, mul_one]
  rw [Nat.choose_symm hiu, show u - (u - i) = i by omega]

/-- The `u`-th difference of the strata of `|D_{u,n}|` is the stratum of `|D_{u,n-2u+1}|`
reindexed by `k - u`, and the strata with `k < u` cancel. -/
private theorem alt_sum_term {u n k : ℕ} (hu : 2 ≤ u) (hn : 2 * u ≤ n) (hk : k < n) :
    ∑ i ∈ range (u + 1),
        (-1 : ℤ) ^ i * (u.choose i : ℤ) * ((n - i - 1 - k + k / u).choose k : ℤ) =
      if u ≤ k then
        ((n - 2 * u + 1 - 1 - (k - u) + (k - u) / u).choose (k - u) : ℤ) else 0 := by
  have hdk : k / u ≤ k := Nat.div_le_self k u
  by_cases hbig : k + u < n
  · have hshift : ∑ i ∈ range (u + 1),
        (-1 : ℤ) ^ i * (u.choose i : ℤ) * ((n - i - 1 - k + k / u).choose k : ℤ) =
        ∑ i ∈ range (u + 1), (-1 : ℤ) ^ i * (u.choose i : ℤ) *
          (((n - 1 - k - u + k / u) + (u - i)).choose k : ℤ) :=
      sum_congr rfl fun i hi => by
        have hiu : i ≤ u := by have := mem_range.mp hi; omega
        rw [show n - i - 1 - k + k / u = n - 1 - k - u + k / u + (u - i) by omega]
    rw [hshift, alt_sum_choose]
    split_ifs with h
    · have hdiv : k / u = (k - u) / u + 1 := by
        have hr := Nat.add_div_right (k - u) (show 0 < u by omega)
        rw [show k - u + u = k by omega] at hr
        omega
      rw [show n - 1 - k - u + k / u = n - 2 * u + 1 - 1 - (k - u) + (k - u) / u by omega]
    · rfl
  · have hkge : u ≤ k := by omega
    simp only [hkge, ite_true]
    by_cases hke : k = u
    · subst hke
      have hn2 : n = 2 * k := by omega
      subst hn2
      have hkk : k / k = 1 := Nat.div_self (by omega)
      have hterm : ∀ i ∈ range (k + 1), i ≠ 0 →
          (-1 : ℤ) ^ i * (k.choose i : ℤ) * ((2 * k - i - 1 - k + k / k).choose k : ℤ) = 0 := by
        intro i hi hine
        have hiu : i ≤ k := by have := mem_range.mp hi; omega
        have hz : (2 * k - i - 1 - k + 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hkk, hz, Nat.cast_zero, mul_zero]
      rw [sum_eq_single (0 : ℕ) hterm (by simp), hkk]
      rw [show 2 * k - 0 - 1 - k + 1 = k by omega]
      rw [show 2 * k - 2 * k + 1 - 1 - (k - k) = 0 by omega]
      simp
    · have hgap : (k - u) / u ≤ (k - u) / 2 := Nat.div_le_div_left hu (by omega)
      have hdiv : k / u = (k - u) / u + 1 := by
        have hr := Nat.add_div_right (k - u) (show 0 < u by omega)
        rw [show k - u + u = k by omega] at hr
        omega
      have hz1 : (0 + (k - u) / u).choose (k - u) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [show n - 2 * u + 1 - 1 - (k - u) = 0 by omega, hz1, Nat.cast_zero]
      refine sum_eq_zero fun i hi => ?_
      have hiu : i ≤ u := by have := mem_range.mp hi; omega
      have hz2 : (n - i - 1 - k + k / u).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hz2, Nat.cast_zero, mul_zero]

/-- The whole alternating sum of the counts telescopes to the count at `n - 2u + 1`. -/
private theorem alt_sum_count {u n : ℕ} (hu : 2 ≤ u) (hn : 2 * u ≤ n) :
    ∑ i ∈ range (u + 1),
        (-1 : ℤ) ^ i * (u.choose i : ℤ) * (schreierAvoidingMultiplesCount u (n - i) : ℤ) =
      (schreierAvoidingMultiplesCount u (n - 2 * u + 1) : ℤ) := by
  have hexp : ∀ i ∈ range (u + 1),
      (-1 : ℤ) ^ i * (u.choose i : ℤ) * (schreierAvoidingMultiplesCount u (n - i) : ℤ) =
        ∑ k ∈ range n,
          (-1 : ℤ) ^ i * (u.choose i : ℤ) * ((n - i - 1 - k + k / u).choose k : ℤ) := by
    intro i hi
    have hiu : i ≤ u := by have := mem_range.mp hi; omega
    rw [count_eq_sum_range hu (show 1 ≤ n - i by omega) (show n - i ≤ n by omega)]
    push_cast
    rw [mul_sum]
  have hstep : ∀ k ∈ range n, ∑ i ∈ range (u + 1),
      (-1 : ℤ) ^ i * (u.choose i : ℤ) * ((n - i - 1 - k + k / u).choose k : ℤ) =
      if u ≤ k then
        ((n - 2 * u + 1 - 1 - (k - u) + (k - u) / u).choose (k - u) : ℤ) else 0 :=
    fun k hk => alt_sum_term hu hn (mem_range.mp hk)
  rw [sum_congr rfl hexp, sum_comm, sum_congr rfl hstep,
    count_eq_sum_range hu (show 1 ≤ n - 2 * u + 1 by omega) (show n - 2 * u + 1 ≤ n - u by omega)]
  push_cast
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le u) (show u ≤ n by omega)]
  have hzero : (∑ i ∈ Ico 0 u, if u ≤ i then
      ((n - 2 * u - (i - u) + (i - u) / u).choose (i - u) : ℤ) else 0) = 0 :=
    sum_eq_zero fun k hk => by
      have hlt : ¬ u ≤ k := by have := (mem_Ico.mp hk).2; omega
      simp only [hlt, ite_false]
  rw [hzero, zero_add, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun j hj => ?_
  simp only [Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]

end

/-- **Fibonacci values and a recurrence for Schreier sets avoiding multiples.** Let $u \ge 2$,
write $|D_{u,n}|$ for the number of Schreier-type sets avoiding multiples of $u$, and write $F_n$
for the Fibonacci numbers, with $F_0 = 0$ and $F_1 = 1$. For $1 \le n \le 2u - 1$,
$|D_{u,n}| = F_n$, and for $n \ge 2u$, as an identity of integers,
$$|D_{u,n}| = \sum_{i=1}^{u} (-1)^{i-1} \binom{u}{i} |D_{u,n-i}| + |D_{u,n-2u+1}|.$$

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Theorem 3 (`integers-2026-A53-thm-3`). -/
public theorem schreierAvoidingMultiplesCount_fib_and_recurrence {u : ℕ} (hu : 2 ≤ u) :
    (∀ n, 1 ≤ n → n ≤ 2 * u - 1 → schreierAvoidingMultiplesCount u n = Nat.fib n) ∧
    ∀ n, 2 * u ≤ n →
      (schreierAvoidingMultiplesCount u n : ℤ) =
        ∑ i ∈ Finset.Icc 1 u,
            (-1 : ℤ) ^ (i - 1) * u.choose i * schreierAvoidingMultiplesCount u (n - i) +
          schreierAvoidingMultiplesCount u (n - 2 * u + 1) := by
  open Finset in
  constructor
  · intro n hn1 hn2
    rw [count_eq_sum hu hn1, ← sum_choose_eq_fib hn1]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k < n := mem_range.mp hk
    by_cases hku : k < u
    · rw [Nat.div_eq_of_lt hku, Nat.add_zero]
    · have h1 : k / u = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [h1, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  · intro n hn
    have hmain := alt_sum_count hu hn
    have hins : Finset.range (u + 1) = insert 0 (Finset.Icc 1 u) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert (by simp)] at hmain
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hmain
    have hsign : ∑ i ∈ Finset.Icc 1 u,
          (-1 : ℤ) ^ i * (u.choose i : ℤ) * (schreierAvoidingMultiplesCount u (n - i) : ℤ) =
        -(∑ i ∈ Finset.Icc 1 u,
          (-1 : ℤ) ^ (i - 1) * (u.choose i : ℤ) *
            (schreierAvoidingMultiplesCount u (n - i) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, -⟩ := Finset.mem_Icc.mp hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [pow_succ, Nat.add_sub_cancel]
      ring
    rw [hsign, ← sub_eq_add_neg] at hmain
    exact (sub_eq_iff_eq_add.mp hmain).trans (add_comm _ _)


namespace schreierAvoidingMultiplesCount_eq_schreierParentD

open Finset

private theorem parent_small {u x : ℕ} (hx : x < 2 * u) : schreierParentD u x = 1 := by
  rw [schreierParentD]
  split_ifs <;> first | rfl | omega

private theorem parent_step {u x : ℕ} (hu : 2 ≤ u) (hx : 2 * u ≤ x) :
    schreierParentD u x = schreierParentD u (x - u) + schreierParentD u (x - 2 * u + 1) := by
  rw [schreierParentD]
  split_ifs <;> first | rfl | omega

-- Before the residue reaches `u`, the two steps lower the quotient by one and two.
private theorem parent_fib {u : ℕ} (hu : 2 ≤ u) (a r : ℕ)
    (hr : 1 ≤ r) (hru : r ≤ u) (ha : a ≤ 2 * (u - r)) :
    schreierParentD u (u * a + r) = Nat.fib (a + 1) := by
  induction a using Nat.strong_induction_on generalizing r with
  | ind a ih =>
    obtain _ | _ | a := a
    · simpa using parent_small (u := u) (x := r) (by omega)
    · rw [Nat.mul_one, parent_small (by omega)]
      decide
    · have hr' : r + 1 ≤ u := by omega
      rw [show u * (a + 1 + 1) + r = u * a + u + u + r by simp only [Nat.mul_succ],
        parent_step hu (by omega),
        show u * a + u + u + r - u = u * (a + 1) + r by rw [Nat.mul_succ]; omega,
        show u * a + u + u + r - 2 * u + 1 = u * a + (r + 1) by omega,
        ih (a + 1) (by omega) r hr hru (by omega),
        ih a (by omega) (r + 1) (by omega) hr' (by omega)]
      calc
        _ = Nat.fib (a + 1) + Nat.fib (a + 1 + 1) := Nat.add_comm ..
        _ = _ := Nat.fib_add_two.symm

private def subseq (u n : ℕ) : ℕ := schreierParentD u (u * (n - 1) + 1)

-- Taking a forward difference with step `u` shifts the parent sequence back by `u - 1`.
private theorem parent_diff {u x : ℕ} (hu : 2 ≤ u) (hx : u ≤ x) :
    (schreierParentD u (x + u) : ℤ) - (schreierParentD u x : ℤ) =
      (schreierParentD u (x - (u - 1)) : ℤ) := by
  rw [parent_step hu (by omega), Nat.add_sub_cancel,
    show x + u - 2 * u + 1 = x - (u - 1) by omega, Nat.cast_add]
  omega

private theorem parent_diff_iter {u : ℕ} (hu : 2 ≤ u) (k x : ℕ)
    (hx : k * (u - 1) + 1 ≤ x) :
    (fwdDiff u)^[k] (fun j : ℕ => (schreierParentD u j : ℤ)) x =
      (schreierParentD u (x - k * (u - 1)) : ℤ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hx
    rw [Function.iterate_succ_apply', fwdDiff, ih (x + u) (by omega), ih x (by omega),
      show x + u - k * (u - 1) = (x - k * (u - 1)) + u by omega,
      parent_diff hu (by omega : u ≤ x - k * (u - 1)), Nat.succ_mul]
    rw [Nat.sub_sub]

private theorem parent_alt_sum {u n : ℕ} (hu : 2 ≤ u) (hn : 2 * u ≤ n) :
    ∑ i ∈ range (u + 1), (-1 : ℤ) ^ i * (u.choose i : ℤ) * (subseq u (n - i) : ℤ) =
      (subseq u (n - 2 * u + 1) : ℤ) := by
  let a := u * (n - u - 1) + 1
  have ha : u * (u - 1) + 1 ≤ a := by
    dsimp [a]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left u (by omega)) 1
  have hw : u * (n - u - 1) = u * (n - 2 * u) + u * (u - 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hd := parent_diff_iter hu u a ha
  have hright : a - u * (u - 1) = u * (n - 2 * u + 1 - 1) + 1 := by
    dsimp [a]
    rw [hw]
    omega
  rw [hright, fwdDiff_iter_eq_sum_shift,
    ← sum_range_reflect (fun i => ((-1 : ℤ) ^ (u - i) * (u.choose i : ℤ)) •
      (schreierParentD u (a + i • u) : ℤ)) (u + 1)] at hd
  change _ = (schreierParentD u (u * (n - 2 * u + 1 - 1) + 1) : ℤ)
  rw [← hd]
  refine sum_congr rfl fun i hi => ?_
  have hiu : i ≤ u := by have := mem_range.mp hi; omega
  simp only [Nat.add_sub_cancel, smul_eq_mul]
  rw [Nat.choose_symm hiu, show u - (u - i) = i by omega]
  have harg : a + (u - i) * u = u * (n - i - 1) + 1 := by
    dsimp [a]
    rw [Nat.mul_comm (u - i) u, add_right_comm, ← Nat.mul_add]
    congr 2
    omega
  rw [harg]
  rfl

private theorem count_eq_subseq {u : ℕ} (hu : 2 ≤ u) (n : ℕ) (hn : 1 ≤ n) :
    schreierAvoidingMultiplesCount u n = subseq u n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < 2 * u
    · rw [(schreierAvoidingMultiplesCount_fib_and_recurrence hu).1 n hn (by omega), subseq,
        parent_fib hu (n - 1) 1 (by decide) (by omega) (by omega),
        show n - 1 + 1 = n by omega]
    · have hlarge : 2 * u ≤ n := by omega
      have hcount := alt_sum_count hu hlarge
      have hparent := parent_alt_sum hu hlarge
      have hsplit : range (u + 1) = insert 0 (Icc 1 u) := by
        ext i
        simp only [mem_range, mem_insert, mem_Icc]
        omega
      rw [hsplit, sum_insert (by simp)] at hcount hparent
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero] at hcount hparent
      have htail :
          ∑ i ∈ Icc 1 u, (-1 : ℤ) ^ i * (u.choose i : ℤ) *
            (schreierAvoidingMultiplesCount u (n - i) : ℤ) =
          ∑ i ∈ Icc 1 u, (-1 : ℤ) ^ i * (u.choose i : ℤ) * (subseq u (n - i) : ℤ) := by
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_Icc.mp hi
        rw [ih (n - i) (by omega) (by omega)]
      rw [htail, ih (n - 2 * u + 1) (by omega) (by omega)] at hcount
      exact_mod_cast (show (schreierAvoidingMultiplesCount u n : ℤ) =
        (subseq u n : ℤ) by omega)

end schreierAvoidingMultiplesCount_eq_schreierParentD

/-- **Schreier sets avoiding multiples are counted by a subsequence of the parent sequence.**
For every integer $u \ge 2$ and every integer $n \ge 1$, the number $|D_{u,n}|$ of Schreier-type
sets avoiding multiples of $u$ equals the term $d_{u,un-(u-1)}$ of the parent sequence $d_{u,m}$.

Source: Hùng Việt Chu, Yubo Geng, Julian King, Steven J. Miller, Garrett Tresch and Zachary Louis
Vasseur, *Linear Recurrences from Counting Schreier-Type Multisets*, INTEGERS 26 (2026),
Article A53, Proposition 3 (`integers-2026-A53-prop-3`). -/
public theorem schreierAvoidingMultiplesCount_eq_schreierParentD {u n : ℕ} (hu : 2 ≤ u)
    (hn : 1 ≤ n) :
    schreierAvoidingMultiplesCount u n = schreierParentD u (u * n - (u - 1)) := by
  have hindex : u * (n - 1) + 1 = u * n - (u - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ]
    omega
  rw [← hindex]
  exact schreierAvoidingMultiplesCount_eq_schreierParentD.count_eq_subseq hu n hn

end MetaMathlibExt
