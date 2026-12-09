/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Digits.BasePhiConjugate

/-!
# The blocks `10^{2m} · 1` and `10^{2m+1} · 0` never occur

We prove `basePhi_no_block_one_zeros_dot`: for every `m ≥ 1`, no base phi expansion of a natural
number has digits `d_{2m} ⋯ d_0 · d_{-1} = 10^{2m} · 1`, and none has digits
`d_{2m+1} ⋯ d_0 · d_{-1} = 10^{2m+1} · 0`.

Write `ψ = 1 - φ` for the conjugate of the golden ratio. If `S` is a base phi expansion of a
natural number `N`, with nonnegative part `P` and negative part `Q`, then
`basePhiValue Q - ∑_{i ∈ P} ψ ^ i` is an integer: by `BasePhiConjugate.pow_repr` the first term is
`c + d φ` and the sum is `a + b ψ` for integers `a, b, c, d`; since
`∑_{i ∈ S} φ ^ i = N = ∑_{i ∈ S} ψ ^ i` (`BasePhiConjugate.conj_sum_eq`), we get `d = -b`, and
`φ + ψ = 1` turns the difference into `c - a - b`. A Bergman expansion whose positions are all at
least `k` has a conjugate sum of absolute value less than `φ ^ (1 - k)`. The two blocks are
treated separately; both use `m ≥ 1`.

* For the block `10^{2m} · 1`, `P` consists of `2m` and positions at least `2m + 2`, so
  `∑_{i ∈ P} ψ ^ i` lies strictly between `φ ^ (-2m) - φ ^ (-2m - 1) > 0` and
  `φ ^ (-2m) + φ ^ (-2m - 1) = φ ^ (1 - 2m) ≤ φ ^ (-1)`. The digit at `-1` gives
  `φ ^ (-1) ≤ basePhiValue Q` (`value_pow_le_of_mem`), and `bergman_value_lt` gives
  `basePhiValue Q < 1`.
* For the block `10^{2m+1} · 0`, `P` consists of `2m + 1` and positions at least `2m + 3`, so
  `∑_{i ∈ P} ψ ^ i` lies strictly between `-φ ^ (-2m - 1) - φ ^ (-2m - 2) = -φ ^ (-2m)`, which
  is at least `-φ ^ (-2)`, and `-φ ^ (-2m - 1) + φ ^ (-2m - 2) < 0`. The negative part satisfies
  `0 ≤ basePhiValue Q` (`Finset.sum_nonneg`), and, because there is no digit at `-1`,
  `bergman_value_lt` gives `basePhiValue Q < φ ^ (-1)`; here `φ ^ (-1) + φ ^ (-2) = 1`.

In both cases these bounds place the integer strictly between `0` and `1`, which is impossible.

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Lemma 1.
-/

open scoped goldenRatio

namespace MetaMathlibExt

namespace BasePhiNoBlockOneZerosDot

open BasePhiRepresentations BasePhiConjugate

-- A finite sum of golden-ratio powers and its conjugate sum share their integer coordinates.
private theorem sum_repr (T : Finset ℤ) :
    ∃ a b : ℤ, ∑ i ∈ T, φ ^ i = a + b * φ ∧ ∑ i ∈ T, ψ ^ i = a + b * ψ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert j T hj ih =>
    obtain ⟨a, b, h₁, h₂⟩ := ih
    obtain ⟨c, d, h₃, h₄⟩ := pow_repr j
    refine ⟨c + a, d + b, ?_, ?_⟩
    · rw [Finset.sum_insert hj, h₁, h₃]
      push_cast
      ring
    · rw [Finset.sum_insert hj, h₂, h₄]
      push_cast
      ring

-- The negative part minus the conjugate of the nonnegative part is an integer.
private theorem exists_int_eq {N : ℕ} {S : Finset ℤ} (h : basePhiValue S = N) :
    ∃ z : ℤ, basePhiValue (S.filter (· < 0)) - ∑ i ∈ S.filter (0 ≤ ·), ψ ^ i = z := by
  obtain ⟨a, b, h₁, h₂⟩ := sum_repr (S.filter (0 ≤ ·))
  obtain ⟨c, d, h₃, h₄⟩ := sum_repr (S.filter (· < 0))
  have hsplit (f : ℤ → ℝ) :
      ∑ i ∈ S.filter (0 ≤ ·), f i + ∑ i ∈ S.filter (· < 0), f i = ∑ i ∈ S, f i := by
    simpa only [not_le] using Finset.sum_filter_add_sum_filter_not S (0 ≤ ·) f
  have hφ := hsplit (φ ^ ·)
  have hψ := hsplit (ψ ^ ·)
  rw [h₁, h₃, ← basePhiValue_eq_sum, h] at hφ
  rw [h₂, h₄, conj_sum_eq h] at hψ
  have hbd : ((b : ℝ) + d) * (φ - ψ) = 0 := by linear_combination hφ - hψ
  have hbd' : (b : ℝ) + d = 0 :=
    (mul_eq_zero.mp hbd).resolve_right
      (sub_ne_zero.mpr (Real.goldenConj_neg.trans Real.goldenRatio_pos).ne')
  refine ⟨c - a - b, ?_⟩
  rw [basePhiValue_eq_sum, h₃, h₂]
  push_cast
  linear_combination φ * hbd' - (b : ℝ) * Real.goldenRatio_add_goldenConj

-- The conjugate sum of a Bergman expansion with positions at least `k` is small.
private theorem abs_conj_sum_lt {T : Finset ℤ} (hT : IsBergmanExpansion T) {k : ℤ}
    (hk : ∀ i ∈ T, k ≤ i) : |∑ i ∈ T, ψ ^ i| < φ ^ (1 - k) := by
  classical
  induction T using Finset.induction_on_min generalizing k with
  | empty => simpa using zpow_pos Real.goldenRatio_pos (1 - k)
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs : IsBergmanExpansion s := fun i hi hj =>
      hT i (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj)
    have h₂ : ∀ i ∈ s, a + 2 ≤ i := by
      intro i hi
      have hai := ha i hi
      have hne : i ≠ a + 1 := fun he =>
        hT a (Finset.mem_insert_self a s) (he ▸ Finset.mem_insert_of_mem hi)
      omega
    have hrest := ih hs h₂
    rw [show 1 - (a + 2) = -a - 1 by ring] at hrest
    have hpow : |ψ ^ a| = φ ^ (-a) := by
      rw [abs_zpow, abs_of_neg Real.goldenConj_neg, ← Real.inv_goldenRatio, inv_zpow']
    have hka : k ≤ a := hk a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert has]
    calc |ψ ^ a + ∑ i ∈ s, ψ ^ i| ≤ |ψ ^ a| + |∑ i ∈ s, ψ ^ i| := abs_add_le _ _
      _ < φ ^ (-a) + φ ^ (-a - 1) := by rw [hpow]; linarith
      _ = φ ^ (-a + 1) := pow_add_prev (-a)
      _ ≤ φ ^ (1 - k) := zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)

-- Reading a run of zeros off a digit block.
private theorem of_hasDigitBlock_replicate {S : Finset ℤ} {w : List ℕ} (n : ℕ) {k : ℤ}
    (h : HasDigitBlock S k (List.replicate n 0 ++ w)) :
    (∀ j : ℕ, j < n → k - j ∉ S) ∧ HasDigitBlock S (k - n) w := by
  induction n generalizing k with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, hasDigitBlock_cons] at h
    obtain ⟨hz, hj⟩ := ih h.2
    refine ⟨fun j hj' => ?_, ?_⟩
    · rcases j with _ | j
      · simpa using h.1
      · simpa [sub_sub, add_comm] using hz j (by omega)
    · simpa [sub_sub, add_comm] using hj

-- The conjugate golden ratio is minus the reciprocal of the golden ratio.
private theorem goldenConj_eq : ψ = -φ ^ (-1 : ℤ) := by
  rw [zpow_neg_one, Real.inv_goldenRatio, neg_neg]

end BasePhiNoBlockOneZerosDot

open BasePhiRepresentations BasePhiConjugate BasePhiNoBlockOneZerosDot in
/-- **The blocks $10^{2m} \cdot 1$ and $10^{2m+1} \cdot 0$ never occur.** For every $m \ge 1$, no
base phi expansion of a natural number has digits
$d_{2m} \cdots d_0 \cdot d_{-1} = 10^{2m} \cdot 1$, and none has digits
$d_{2m+1} \cdots d_0 \cdot d_{-1} = 10^{2m+1} \cdot 0$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Lemma 1 (`integers-2024-A24-lem-1`). -/
public theorem basePhi_no_block_one_zeros_dot (m : ℕ) (hm : 1 ≤ m) (N : ℕ)
    (S : Finset ℤ) (hS : IsBasePhiExpansion N S) :
    ¬ HasDigitBlock S (2 * m) (1 :: List.replicate (2 * m) 0 ++ [1]) ∧
      ¬ HasDigitBlock S (2 * m + 1) (1 :: List.replicate (2 * m + 1) 0 ++ [0]) := by
  obtain ⟨hB, hval⟩ := hS
  obtain ⟨z, hz⟩ := exists_int_eq hval
  set P := S.filter (0 ≤ ·)
  set Q := S.filter (· < 0)
  have hQB : IsBergmanExpansion Q := fun i hi hj =>
    hB i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have hP {i : ℤ} : i ∈ P ↔ i ∈ S ∧ 0 ≤ i := Finset.mem_filter
  have hQ {i : ℤ} : i ∈ Q ↔ i ∈ S ∧ i < 0 := Finset.mem_filter
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  -- An integer strictly between `0` and `1` gives the contradiction.
  have key (h₀ : 0 < basePhiValue Q - ∑ i ∈ P, ψ ^ i)
      (h₁ : basePhiValue Q - ∑ i ∈ P, ψ ^ i < 1) : False := by
    rw [hz] at h₀ h₁
    have h₀' : 0 < z := by exact_mod_cast h₀
    have h₁' : z < 1 := by exact_mod_cast h₁
    omega
  constructor
  · intro h
    rw [List.cons_append, hasDigitBlock_cons] at h
    obtain ⟨htop, hblock⟩ := h
    obtain ⟨hzero, hlast⟩ := of_hasDigitBlock_replicate (2 * m) hblock
    have htop' : (2 * m : ℤ) ∈ S := htop.mpr rfl
    have hlow : (-1 : ℤ) ∈ S := by
      have := (hasDigitBlock_cons S _ 1 []).mp hlast
      simpa using this.1
    -- The nonnegative part is `2m` followed by positions at least `2m + 2`.
    have hmemP : (2 * m : ℤ) ∈ P := hP.mpr ⟨htop', by omega⟩
    have hrest : ∀ i ∈ P.erase (2 * m), 2 * (m : ℤ) + 2 ≤ i := by
      intro i hi
      obtain ⟨hne, hiP⟩ := Finset.mem_erase.mp hi
      obtain ⟨hiS, hi0⟩ := hP.mp hiP
      have hne1 : i ≠ 2 * m + 1 := fun he => hB _ htop' (he ▸ hiS)
      by_contra hlt
      have := hzero (2 * m - 1 - i).toNat (by omega)
      rw [show (2 * m : ℤ) - 1 - ((2 * m - 1 - i).toNat : ℕ) = i by omega] at this
      exact this hiS
    have hbound := abs_conj_sum_lt (fun i hi hj =>
      hB i (hP.mp (Finset.mem_of_mem_erase hi)).1 (hP.mp (Finset.mem_of_mem_erase hj)).1) hrest
    rw [show 1 - (2 * (m : ℤ) + 2) = -(2 * m) - 1 by ring] at hbound
    have hsum : ∑ i ∈ P, ψ ^ i = φ ^ (-(2 * m : ℤ)) + ∑ i ∈ P.erase (2 * m), ψ ^ i := by
      rw [← Finset.add_sum_erase P _ hmemP, even_pow_eq ⟨m, by ring⟩]
    -- The negative part contains `-1`.
    have hQlow : φ ^ (-1 : ℤ) ≤ basePhiValue Q := value_pow_le_of_mem (hQ.mpr ⟨hlow, by omega⟩)
    have hQhigh : basePhiValue Q < φ ^ (0 : ℤ) := bergman_value_lt hQB fun i hi => (hQ.mp hi).2
    have hlt : φ ^ (-(2 * m : ℤ) - 1) < φ ^ (-(2 * m : ℤ)) :=
      zpow_lt_zpow_right₀ Real.one_lt_goldenRatio (by omega)
    have hle : φ ^ (-(2 * m : ℤ) + 1) ≤ φ ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
    have hadd := pow_add_prev (-(2 * m : ℤ))
    obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hbound
    rw [zpow_zero] at hQhigh
    exact key (by rw [hsum]; linarith) (by rw [hsum]; linarith)
  · intro h
    rw [List.cons_append, hasDigitBlock_cons] at h
    obtain ⟨htop, hblock⟩ := h
    obtain ⟨hzero, hlast⟩ := of_hasDigitBlock_replicate (2 * m + 1) hblock
    have htop' : (2 * m + 1 : ℤ) ∈ S := htop.mpr rfl
    have hlow : (-1 : ℤ) ∉ S := by
      have := (hasDigitBlock_cons S _ 0 []).mp hlast
      have h1 := this.1
      push_cast at h1
      rw [show (2 * m + 1 : ℤ) - 1 - (2 * m + 1) = -1 by ring] at h1
      simpa using h1
    -- The nonnegative part is `2m + 1` followed by positions at least `2m + 3`.
    have hmemP : (2 * m + 1 : ℤ) ∈ P := hP.mpr ⟨htop', by omega⟩
    have hrest : ∀ i ∈ P.erase (2 * m + 1), 2 * (m : ℤ) + 3 ≤ i := by
      intro i hi
      obtain ⟨hne, hiP⟩ := Finset.mem_erase.mp hi
      obtain ⟨hiS, hi0⟩ := hP.mp hiP
      have hne1 : i ≠ 2 * m + 2 := fun he =>
        hB _ htop' (by rw [he] at hiS; convert hiS using 1; ring)
      by_contra hlt
      have := hzero (2 * m - i).toNat (by omega)
      rw [show (2 * m + 1 : ℤ) - 1 - ((2 * m - i).toNat : ℕ) = i by omega] at this
      exact this hiS
    have hbound := abs_conj_sum_lt (fun i hi hj =>
      hB i (hP.mp (Finset.mem_of_mem_erase hi)).1 (hP.mp (Finset.mem_of_mem_erase hj)).1) hrest
    rw [show 1 - (2 * (m : ℤ) + 3) = -(2 * m) - 1 - 1 by ring] at hbound
    have hodd : ψ ^ (2 * m + 1 : ℤ) = -φ ^ (-(2 * m : ℤ) - 1) := by
      rw [zpow_add_one₀ Real.goldenConj_ne_zero, even_pow_eq ⟨m, by ring⟩]
      rw [goldenConj_eq, mul_neg, ← zpow_add₀ Real.goldenRatio_ne_zero]
      ring_nf
    have hsum : ∑ i ∈ P, ψ ^ i =
        -φ ^ (-(2 * m : ℤ) - 1) + ∑ i ∈ P.erase (2 * m + 1), ψ ^ i := by
      rw [← Finset.add_sum_erase P _ hmemP, hodd]
    -- The negative part has no digit at `-1`.
    have hQlow : 0 ≤ basePhiValue Q :=
      Finset.sum_nonneg fun i _ => (zpow_pos Real.goldenRatio_pos i).le
    have hQhigh : basePhiValue Q < φ ^ (-1 : ℤ) := bergman_value_lt hQB fun i hi => by
      obtain ⟨hiS, hi0⟩ := hQ.mp hi
      have : i ≠ -1 := fun he => hlow (he ▸ hiS)
      omega
    have hlt : φ ^ (-(2 * m : ℤ) - 1 - 1) < φ ^ (-(2 * m : ℤ) - 1) :=
      zpow_lt_zpow_right₀ Real.one_lt_goldenRatio (by omega)
    have hle : φ ^ (-(2 * m : ℤ)) ≤ φ ^ (-1 - 1 : ℤ) :=
      zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)
    have hadd := pow_add_prev (-(2 * m : ℤ) - 1)
    have hone := pow_add_prev (-1 : ℤ)
    rw [show (-(2 * m : ℤ) - 1 + 1) = -(2 * m) by ring] at hadd
    rw [show (-1 + 1 : ℤ) = 0 by ring, zpow_zero] at hone
    obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hbound
    exact key (by rw [hsum]; linarith) (by rw [hsum]; linarith)

end MetaMathlibExt
