/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum

/-!
# Consecutive zero sums with interval weights

For $n \ge 2$ and $1 \le r \le n - 1$, the least length forcing a nonempty consecutive zero-sum
block in $\mathbb{Z}_n$ with weights from $\{1, \ldots, r\}$ is $\lceil n/r \rceil$. For the upper
bound, repeat each term $r$ times and count the copies in an unweighted zero-sum block. For the
lower bound, a shorter sequence of ones has positive integer weighted block sums below $n$.

## References

* Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants of
  $\mathbb{Z}_n$*, INTEGERS 24 (2024), Article A38, pp. 1–16, Theorem 7.1, p. 13.
  https://math.colgate.edu/~integers/y38/y38.pdf
* Santanu Mondal, Krishnendu Paul and Shameek Paul, *On a different weighted zero-sum constant*,
  Discrete Mathematics 346 (2023), no. 6, Article 113350, Theorem 1 (the unweighted bound cited
  in Theorem 7.1, used here via `MetaMathlibExt.consecutive_constant_eq_card`).
* X. Xia and Z. Li, *Some Davenport constants with weights and Adhikari and Rath's conjecture*,
  Ars Combinatoria 88 (2008), pp. 83–95, Theorem 3(i) (cited for the lower bound in Theorem 7.1;
  here the lower bound is proved directly).
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence of consecutive terms; `C_A(M)` is its least element. -/
local notation "consecutiveSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → R, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0}

/-- **Consecutive weighted zero-sum constant for interval weights.** Let $n \ge 2$ and
$1 \le r \le n - 1$, and let $A \subseteq \mathbb{Z}_n$ be the set of residues of
$1, 2, \dots, r$. Let $C_A(n)$ be the least positive integer $k$ such that every sequence
$x_1, \dots, x_k$ in $\mathbb{Z}_n$ has indices $s \le t$ and weights $a_s, \dots, a_t \in A$
with $a_s x_s + \dots + a_t x_t = 0$. Then $C_A(n) = \lceil n / r \rceil$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 7.1 (`integers-2024-A38-thm-7-1`). -/
public theorem consecutive_interval_weights {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hrn : r ≤ n - 1) :
    IsLeast (consecutiveSet (ZMod n) (ZMod n) ((fun j : ℕ => (j : ZMod n)) '' Set.Icc 1 r))
      ⌈(n : ℚ) / r⌉₊ := by
  have hr₀ : 0 < (r : ℚ) := by exact_mod_cast hr
  have : NeZero n := ⟨by omega⟩
  constructor
  · let k := ⌈(n : ℚ) / r⌉₊
    have hnr : n ≤ k * r := by
      exact_mod_cast (div_le_iff₀ hr₀).mp (Nat.le_ceil ((n : ℚ) / r))
    refine ⟨Nat.ceil_pos.mpr (div_pos (by exact_mod_cast (show 0 < n by omega)) hr₀), fun x => ?_⟩
    -- The first `n` entries of the repeated sequence suffice.
    let p (j : Fin n) : Fin k := ⟨j.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (j.isLt.trans_le hnr)⟩
    have hex := (consecutive_constant_eq_card (ZMod n)).1.2
    rw [ZMod.card] at hex
    obtain ⟨s, t, hst, a, ha, hsum⟩ := hex (x ∘ p)
    have hzero : ∑ j ∈ Finset.Icc s t, x (p j) = 0 := by
      calc
        _ = ∑ j ∈ Finset.Icc s t, a j • (x ∘ p) j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [show a j = 1 from ha j hj, one_zsmul, Function.comp_apply]
        _ = 0 := hsum
    let fiber (i : Fin k) := (Finset.Icc s t).filter (fun j => p j = i)
    have hp : Monotone p := fun _ _ h => Nat.div_le_div_right h
    refine ⟨p s, p t, hp hst, fun i => ((fiber i).card : ZMod n), ?_, ?_⟩
    · intro i hi
      refine ⟨(fiber i).card, ⟨?_, ?_⟩, rfl⟩
      · -- Every index between the projected endpoints is hit.
        obtain ⟨hsi, hit⟩ := Finset.mem_Icc.mp hi
        have hjt : max s.val (i.val * r) ≤ t.val :=
          max_le hst ((Nat.le_div_iff_mul_le hr).mp hit)
        let j : Fin n := ⟨max s.val (i.val * r), hjt.trans_lt t.isLt⟩
        have hsj : s ≤ j := le_max_left s.val (i.val * r)
        apply Finset.card_pos.mpr
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsj, hjt⟩, ?_⟩⟩
        apply Fin.ext
        change max s.val (i.val * r) / r = i.val
        have hmono : Monotone (fun u : ℕ => u / r) := fun _ _ h => Nat.div_le_div_right h
        change s.val / r ≤ i.val at hsi
        rw [hmono.map_max, Nat.mul_div_cancel _ hr, max_eq_right hsi]
      · -- Remainders distinguish entries with the same quotient.
        rw [← Finset.card_range r]
        refine Finset.card_le_card_of_injOn (fun j : Fin n => j.val % r)
          (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hr)) ?_
        intro j hj l hl heq
        change j.val % r = l.val % r at heq
        have hq : j.val / r = l.val / r := congrArg Fin.val
          ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hl).2.symm)
        exact Fin.ext (by rw [← Nat.mod_add_div j.val r, ← Nat.mod_add_div l.val r, heq, hq])
    · calc
        _ = ∑ i ∈ Finset.Icc (p s) (p t), ∑ _j ∈ fiber i, x i := by
          exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ Finset.Icc s t, x (p j) := by
          apply Finset.sum_fiberwise_of_maps_to'
          intro j hj
          obtain ⟨hsj, hjt⟩ := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr ⟨hp hsj, hp hjt⟩
        _ = 0 := hzero
  · rintro k ⟨_, hk⟩
    obtain ⟨s, t, hst, a, ha, hsum⟩ := hk (fun _ => 1)
    have hw (i : Fin k) (hi : i ∈ Finset.Icc s t) : 1 ≤ (a i).val ∧ (a i).val ≤ r := by
      obtain ⟨j, hj, hja⟩ := ha i hi
      rw [← show (j : ZMod n) = a i from hja, ZMod.val_natCast_of_lt (show j < n by
        have := hj.2
        omega)]
      exact hj
    let m := ∑ i ∈ Finset.Icc s t, (a i).val
    have hm : 0 < m := Finset.sum_pos (fun i hi => (hw i hi).1) (Finset.nonempty_Icc.mpr hst)
    have hmr : m ≤ k * r := calc
      _ ≤ ∑ _i ∈ Finset.Icc s t, r := Finset.sum_le_sum fun i hi => (hw i hi).2
      _ = (Finset.Icc s t).card * r := by simp
      _ ≤ k * r := Nat.mul_le_mul_right r (by simpa using Finset.card_le_univ (Finset.Icc s t))
    have hmzero : (m : ZMod n) = 0 := by
      simpa [m, Nat.cast_sum, ZMod.natCast_zmod_val, smul_eq_mul] using hsum
    have hnk : n ≤ k * r := (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m n).mp hmzero)).trans hmr
    apply Nat.ceil_le.mpr ((div_le_iff₀ hr₀).mpr ?_)
    exact_mod_cast hnk

end MetaMathlibExt
