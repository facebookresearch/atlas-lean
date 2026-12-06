/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers
import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsBergmanLowestPositionLucasInterval
import MathlibExt.NumberTheory.Digits.BergmanLucasOddAdd

/-!
# Recursive structure theorem for base phi expansions, part (A)

We prove `basePhi_recursive_structure`: for $n \ge 2$, with $L_j$ the Lucas numbers,
(I) for $1 \le k \le L_{2n-2} - 1$ the base phi expansion of $L_{2n+1} + k$ is obtained from that
of $L_{2n-1} + k$ by removing the digits at $2n-1$ and $-2n$ and adding digits at $2n+1$, $1-2n$
and $-2n-2$; (K) for the same $k$ the expansion of $L_{2n+1} + L_{2n-1} + k$ is obtained from it by
removing the digit at $-2n$ and adding digits at $2n+1$ and $-2n-2$; (J) for $k \le L_{2n-3}$ the
expansion of $L_{2n+1} + L_{2n-2} + k$ is obtained from that of $L_{2n-2} + k$ by removing the
digit at $2-2n$ and adding digits at $2n+1$, $1-2n$ and $-2n-2$.

The greatest occupied position of an expansion comes from bounding its value between two
powers of the golden ratio, and the least one from `bergman_lowest_position_lucasInterval`. For
part (I) the digit two positions above the least one is zero, because otherwise the expansion
of $L_{2n+1} + k$ given by `bergman_lucas_odd_add` would have two adjacent digits $1$. In each
part the proposed set has no two adjacent positions and the right value, so it is the expansion
by uniqueness (`IsBasePhiExpansion.iff_eq_of_bergman_value`).

## References

* F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24
  (arXiv:2305.08349), Theorem 2.
-/

open scoped goldenRatio

namespace MetaMathlibExt

open BasePhiRepresentations (pow_add_prev bergman_value_lt value_pow_le_of_mem)
open BasePhiLucasPowers (pair_value lucas_even_gt lucas_odd_lt lucas_odd_add_one_gt
  lucas_even_sub_one_lt)

namespace basePhi_recursive_structure

-- A Bergman expansion with value in `[φ ^ j, φ ^ (j + 1))` has greatest position `j`.
private theorem top {T : Finset ℤ} (hT : IsBergmanExpansion T) {j : ℤ}
    (hlo : φ ^ j ≤ basePhiValue T) (hhi : basePhiValue T < φ ^ (j + 1)) :
    j ∈ T ∧ ∀ i ∈ T, i ≤ j := by
  have hle : ∀ i ∈ T, i ≤ j := fun i hi =>
    Int.lt_add_one_iff.mp ((zpow_lt_zpow_iff_right₀ Real.one_lt_goldenRatio).mp
      ((value_pow_le_of_mem hi).trans_lt hhi))
  refine ⟨?_, hle⟩
  by_contra hj
  have := bergman_value_lt hT (k := j) fun i hi =>
    lt_of_le_of_ne (hle i hi) fun h => hj (h ▸ hi)
  linarith

-- The least position of a nonempty Bergman expansion, read off from its Lucas interval.
private theorem bottom {T : Finset ℤ} (hT : IsBergmanExpansion T) {N : ℕ}
    (hN : basePhiValue T = N) {x : ℤ} (hx : x ∈ T) (m : ℕ) :
    (N ∈ Set.Icc (lucasNumber (2 * m)) (lucasNumber (2 * m + 1)) →
      -(2 * (m : ℤ)) ∈ T ∧ ∀ i ∈ T, -(2 * (m : ℤ)) ≤ i) ∧
    (N ∈ Set.Icc (lucasNumber (2 * m + 1) + 1) (lucasNumber (2 * m + 2) - 1) →
      -(2 * (m : ℤ) + 2) ∈ T ∧ ∀ i ∈ T, -(2 * (m : ℤ) + 2) ≤ i) := by
  have hne : T.Nonempty := ⟨x, hx⟩
  obtain ⟨h₁, h₂⟩ :=
    bergman_lowest_position_lucasInterval N m hT hN (Finset.isLeast_min' T hne)
  have hmem := T.min'_mem hne
  have hmin : ∀ i ∈ T, T.min' hne ≤ i := fun i hi => T.min'_le i hi
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show -(2 * (m : ℤ)) = T.min' hne by have := h₁ h; omega]
    exact ⟨hmem, hmin⟩
  · rw [show -(2 * (m : ℤ) + 2) = T.min' hne by have := h₂ h; omega]
    exact ⟨hmem, hmin⟩

-- The end positions of the expansion of `L (2n-1) + k` for `1 ≤ k ≤ L (2n-2) - 1`.
private theorem odd_facts {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hk' : k + 1 ≤ lucasNumber (2 * n - 2)) {T : Finset ℤ}
    (hT : IsBasePhiExpansion (lucasNumber (2 * n - 1) + k) T) :
    (2 * n - 1 : ℤ) ∈ T ∧ -(2 * n : ℤ) ∈ T ∧ ∀ i ∈ T, -(2 * n : ℤ) ≤ i ∧ i ≤ 2 * n - 1 := by
  obtain ⟨hB, hV⟩ := hT
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hV
  rw [show 2 * (m + 1) - 2 = 2 * m by omega] at hk'
  have hrec : lucasNumber (2 * m + 2) = lucasNumber (2 * m + 1) + lucasNumber (2 * m) := rfl
  have hlo : φ ^ (2 * (m : ℤ) + 1) ≤ basePhiValue T := by
    have h := lucas_odd_add_one_gt m
    have h' : (lucasNumber (2 * m + 1) : ℝ) + 1 ≤ ((lucasNumber (2 * m + 1) + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : lucasNumber (2 * m + 1) + 1 ≤ lucasNumber (2 * m + 1) + k)
    push_cast at h
    rw [hV]
    linarith
  have hhi : basePhiValue T < φ ^ (2 * (m : ℤ) + 1 + 1) := by
    have h := lucas_even_sub_one_lt m
    have h' : ((lucasNumber (2 * m + 1) + k : ℕ) : ℝ) + 1 ≤ (lucasNumber (2 * m + 2) : ℝ) := by
      exact_mod_cast (by omega : lucasNumber (2 * m + 1) + k + 1 ≤ lucasNumber (2 * m + 2))
    push_cast at h
    rw [hV, show 2 * (m : ℤ) + 1 + 1 = 2 * m + 2 by ring]
    linarith
  obtain ⟨htop, hmax⟩ := top hB hlo hhi
  obtain ⟨hbot, hmin⟩ := (bottom hB hV htop m).2 ⟨by omega, by omega⟩
  push_cast
  refine ⟨by convert htop using 1; ring, by convert hbot using 1; ring, fun i hi => ?_⟩
  have := hmin i hi
  have := hmax i hi
  constructor <;> linarith

-- The end positions of the expansion of `L (2n-2) + k` for `k ≤ L (2n-3)`.
private theorem even_facts {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ lucasNumber (2 * n - 3))
    {T : Finset ℤ} (hT : IsBasePhiExpansion (lucasNumber (2 * n - 2) + k) T) :
    (2 * n - 2 : ℤ) ∈ T ∧ (2 - 2 * n : ℤ) ∈ T ∧ ∀ i ∈ T, 2 - 2 * n ≤ i ∧ i ≤ 2 * n - 2 := by
  obtain ⟨hB, hV⟩ := hT
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show 2 * (m + 2) - 2 = 2 * m + 2 by omega] at hV
  rw [show 2 * (m + 2) - 3 = 2 * m + 1 by omega] at hk
  have hrec : lucasNumber (2 * m + 3) = lucasNumber (2 * m + 2) + lucasNumber (2 * m + 1) := rfl
  have hlo : φ ^ (2 * (m : ℤ) + 2) ≤ basePhiValue T := by
    have h := lucas_even_gt (m + 1)
    have h' : (lucasNumber (2 * m + 2) : ℝ) ≤ ((lucasNumber (2 * m + 2) + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : lucasNumber (2 * m + 2) ≤ lucasNumber (2 * m + 2) + k)
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h
    push_cast at h
    rw [hV]
    linarith
  have hhi : basePhiValue T < φ ^ (2 * (m : ℤ) + 2 + 1) := by
    have h := lucas_odd_lt (m + 1)
    have h' : ((lucasNumber (2 * m + 2) + k : ℕ) : ℝ) ≤ (lucasNumber (2 * m + 3) : ℝ) := by
      exact_mod_cast (by omega : lucasNumber (2 * m + 2) + k ≤ lucasNumber (2 * m + 3))
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at h
    push_cast at h
    rw [hV, show 2 * (m : ℤ) + 2 + 1 = 2 * m + 3 by ring]
    linarith
  obtain ⟨htop, hmax⟩ := top hB hlo hhi
  obtain ⟨hbot, hmin⟩ := (bottom hB hV htop (m + 1)).1
    ⟨by rw [show 2 * (m + 1) = 2 * m + 2 by ring]; omega,
      by rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]; omega⟩
  push_cast at hbot hmin ⊢
  refine ⟨by convert htop using 1; ring, by convert hbot using 1; ring, fun i hi => ?_⟩
  have := hmin i hi
  have := hmax i hi
  constructor <;> linarith

private theorem bergman_insert {U : Finset ℤ} {x : ℤ} (hU : IsBergmanExpansion U)
    (h : ∀ y ∈ U, y + 1 ≠ x ∧ x + 1 ≠ y) : IsBergmanExpansion (insert x U) := by
  intro i hi hj
  rcases Finset.mem_insert.mp hi with rfl | hi <;> rcases Finset.mem_insert.mp hj with hj | hj
  · omega
  · exact (h _ hj).2 rfl
  · exact (h _ hi).1 hj
  · exact hU i hi hj

private theorem bergman_erase {U : Finset ℤ} (hU : IsBergmanExpansion U) (x : ℤ) :
    IsBergmanExpansion (U.erase x) :=
  fun i hi hj => hU i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)

private theorem value_insert {U : Finset ℤ} {x : ℤ} (hx : x ∉ U) :
    basePhiValue (insert x U) = φ ^ x + basePhiValue U :=
  Finset.sum_insert hx

private theorem value_erase {U : Finset ℤ} {x : ℤ} (hx : x ∈ U) :
    basePhiValue U = φ ^ x + basePhiValue (U.erase x) :=
  (Finset.add_sum_erase U _ hx).symm

private theorem pow_add_prev' (i j l : ℤ) (hj : j = i - 1) (hl : l = i + 1) :
    φ ^ i + φ ^ j = φ ^ l := by
  subst hj hl
  exact pow_add_prev i

end basePhi_recursive_structure

open basePhi_recursive_structure

/-- **Recursive structure theorem for base phi expansions, part (A).** Let $n \ge 2$ and let $L_j$
be the Lucas numbers; $k$ denotes a natural number, and base phi expansions are given as sets of
positions of digits $1$.
(I) If $1 \le k \le L_{2n-2} - 1$, $T$ is a base phi expansion of $L_{2n-1} + k$ and $S$ is a base
phi expansion of $L_{2n+1} + k$, then $2n-1 \in T$, $2n-2 \notin T$, $1-2n \notin T$, $-2n \in T$
and $S = (T \setminus \{2n-1, -2n\}) \cup \{2n+1, 1-2n, -2n-2\}$.
(K) If $1 \le k \le L_{2n-2} - 1$, $T$ is a base phi expansion of $L_{2n-1} + k$ and $S$ is a base
phi expansion of $L_{2n+1} + L_{2n-1} + k$, then $2n-1 \in T$, $2n-2 \notin T$, $1-2n \notin T$,
$-2n \in T$ and $S = (T \setminus \{-2n\}) \cup \{2n+1, -2n-2\}$.
(J) If $0 \le k \le L_{2n-3}$, $T$ is a base phi expansion of $L_{2n-2} + k$ and $S$ is a base phi
expansion of $L_{2n+1} + L_{2n-2} + k$, then $2n-2 \in T$, $2n-3 \notin T$, $3-2n \notin T$,
$2-2n \in T$ and $S = (T \setminus \{2-2n\}) \cup \{2n+1, 1-2n, -2n-2\}$.

In the paper's word notation, where $\beta(M)$ is the expansion of $M$ written as a word of digits
(with $\cdot$ between positions $0$ and $-1$) and $(10)^{-1}$, $(01)^{-1}$ cancel a leading $10$
and a trailing $01$, these are
$\beta(L_{2n+1}+k) = 1000\,(10)^{-1}\,\beta(L_{2n-1}+k)\,(01)^{-1}\,1001$,
$\beta(L_{2n+1}+L_{2n-1}+k) = 1010\,(10)^{-1}\,\beta(L_{2n-1}+k)\,(01)^{-1}\,0001$ and
$\beta(L_{2n+1}+L_{2n-2}+k) = 10010\,(10)^{-1}\,\beta(L_{2n-2}+k)\,(01)^{-1}\,001001$. The
source's ranges $k \le L_{2n} - 1$ for (I) and (K) and $k \le L_{2n-1}$ for (J) are too wide: for
$n = 2$ and $k = 3$, $\beta(L_3 + 3) = \beta(7) = 10000 \cdot 0001$ has no digit $1$ at
position $3$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 2 (`integers-2024-A24-thm-2`). -/
public theorem basePhi_recursive_structure (n : ℕ) (T S : Finset ℤ) :
    (2 ≤ n → ∀ k, 1 ≤ k → k + 1 ≤ lucasNumber (2 * n - 2) →
      IsBasePhiExpansion (lucasNumber (2 * n - 1) + k) T →
      IsBasePhiExpansion (lucasNumber (2 * n + 1) + k) S →
        (2 * n - 1 : ℤ) ∈ T ∧ (2 * n - 2 : ℤ) ∉ T ∧ (1 - 2 * n : ℤ) ∉ T ∧ -(2 * n : ℤ) ∈ T ∧
          S = insert (2 * n + 1 : ℤ) (insert (1 - 2 * n : ℤ) (insert (-2 * n - 2 : ℤ)
            ((T.erase (2 * n - 1 : ℤ)).erase (-(2 * n : ℤ)))))) ∧
    (2 ≤ n → ∀ k, 1 ≤ k → k + 1 ≤ lucasNumber (2 * n - 2) →
      IsBasePhiExpansion (lucasNumber (2 * n - 1) + k) T →
      IsBasePhiExpansion (lucasNumber (2 * n + 1) + lucasNumber (2 * n - 1) + k) S →
        (2 * n - 1 : ℤ) ∈ T ∧ (2 * n - 2 : ℤ) ∉ T ∧ (1 - 2 * n : ℤ) ∉ T ∧ -(2 * n : ℤ) ∈ T ∧
        S = insert (2 * n + 1 : ℤ) (insert (-2 * n - 2 : ℤ) (T.erase (-(2 * n : ℤ))))) ∧
    (2 ≤ n → ∀ k, k ≤ lucasNumber (2 * n - 3) →
      IsBasePhiExpansion (lucasNumber (2 * n - 2) + k) T →
      IsBasePhiExpansion (lucasNumber (2 * n + 1) + lucasNumber (2 * n - 2) + k) S →
        (2 * n - 2 : ℤ) ∈ T ∧ (2 * n - 3 : ℤ) ∉ T ∧ (3 - 2 * n : ℤ) ∉ T ∧ (2 - 2 * n : ℤ) ∈ T ∧
          S = insert (2 * n + 1 : ℤ) (insert (1 - 2 * n : ℤ) (insert (-2 * n - 2 : ℤ)
            (T.erase (2 - 2 * n : ℤ))))) := by
  -- `L (2n+1) = L (2n) + L (2n-1)` and `L (2n) = φ ^ (2n) + φ ^ (-2n)`.
  have hrec : 1 ≤ n →
      lucasNumber (2 * n + 1) = lucasNumber (2 * n) + lucasNumber (2 * n - 1) := by
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Nat.add_sub_cancel]
    rfl
  have hpair := pair_value n
  have e₁ := pow_add_prev' (2 * n) (2 * n - 1) (2 * n + 1) (by ring) (by ring)
  have e₂ := pow_add_prev' (-(2 * n)) (-2 * n - 1) (1 - 2 * n) (by ring) (by ring)
  have e₃ := pow_add_prev' (-2 * n - 1) (-2 * n - 2) (-(2 * n)) (by ring) (by ring)
  have e₄ := pow_add_prev' (1 - 2 * n) (-(2 * n)) (2 - 2 * n) (by ring) (by ring)
  have e₅ := pow_add_prev' (2 * n + 1) (2 * n) (2 * n + 2) (by ring) (by ring)
  -- `L (2n+1) = L (2n+2) - L (2n)`, written with powers of `φ`.
  have hL : (lucasNumber (2 * n + 1) : ℝ) =
      φ ^ (2 * (n : ℤ) + 2) + φ ^ (-2 * (n : ℤ) - 2) - φ ^ (2 * (n : ℤ)) -
        φ ^ (-(2 * (n : ℤ))) := by
    have h₂ := pair_value (n + 1)
    have hr : lucasNumber (2 * (n + 1)) = lucasNumber (2 * n + 1) + lucasNumber (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring]
      rfl
    rw [hr] at h₂
    push_cast at h₂
    rw [show 2 * ((n : ℤ) + 1) = 2 * n + 2 by ring,
      show -(2 * (n : ℤ) + 2) = -2 * n - 2 by ring] at h₂
    linarith
  refine ⟨fun hn k hk hk' hT hS => ?_, fun hn k hk hk' hT hS => ?_, fun hn k hk hT hS => ?_⟩
  · obtain ⟨htop, hbot, hbd⟩ := odd_facts hn hk hk' hT
    have h₁ : (2 * n - 2 : ℤ) ∉ T := fun h => hT.1 _ h (by convert htop using 1; ring)
    have h₂ : (1 - 2 * n : ℤ) ∉ T := fun h => hT.1 _ hbot (by convert h using 1; ring)
    have h₃ : (2 - 2 * n : ℤ) ∉ T := by
      intro h
      obtain ⟨b, hb⟩ := (bergman_lucas_odd_add n hn).1 k hk (by omega) T S (-(2 * n : ℤ))
        (2 * n - 1) hT.1 hT.2 ⟨hbot, by intro i hi; exact (hbd i hi).1⟩
        ⟨htop, by intro i hi; exact (hbd i hi).2⟩ hS.1 hS.2
      have hb₃ : b + 3 ∈ S := by rw [hb]; simp
      have hb₄ : b + 3 + 1 ∈ S := by
        rw [hb]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨2 - 2 * n, ?_, by ring⟩)
        simp only [Finset.mem_erase]
        exact ⟨by omega, by omega, h⟩
      exact hS.1 _ hb₃ hb₄
    let U := (T.erase (2 * n - 1 : ℤ)).erase (-(2 * n : ℤ))
    have hU : ∀ y ∈ U, 3 - 2 * (n : ℤ) ≤ y ∧ y ≤ 2 * n - 3 := by
      intro y hy
      simp only [U, Finset.mem_erase] at hy
      obtain ⟨hy₁, hy₂, hyT⟩ := hy
      have := hbd y hyT
      have : y ≠ 1 - 2 * n := fun e => h₂ (e ▸ hyT)
      have : y ≠ 2 - 2 * n := fun e => h₃ (e ▸ hyT)
      have : y ≠ 2 * n - 2 := fun e => h₁ (e ▸ hyT)
      omega
    refine ⟨htop, h₁, h₂, hbot, (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp hS⟩
    · refine bergman_insert (bergman_insert (bergman_insert
        (bergman_erase (bergman_erase hT.1 _) _) ?_) ?_) ?_
      · intro y hy
        have := hU y hy
        omega
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · omega
        · have := hU y hy
          omega
      · intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | rfl | hy
        · omega
        · omega
        · have := hU y hy
          omega
    · have hTv := hT.2
      rw [value_erase htop, value_erase (Finset.mem_erase.mpr ⟨by omega, hbot⟩)] at hTv
      rw [value_insert, value_insert, value_insert]
      · change _ + (_ + (_ + basePhiValue U)) = _
        push_cast at hTv ⊢
        rw [hrec (by omega)]
        push_cast
        linear_combination hTv + hpair - e₁ - e₂ + e₃
      · intro h
        have := hU _ h
        omega
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · omega
        · have := hU _ h
          omega
      · intro h
        simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · omega
        · omega
        · have := hU _ h
          omega
  · obtain ⟨htop, hbot, hbd⟩ := odd_facts hn hk hk' hT
    have h₁ : (2 * n - 2 : ℤ) ∉ T := fun h => hT.1 _ h (by convert htop using 1; ring)
    have h₂ : (1 - 2 * n : ℤ) ∉ T := fun h => hT.1 _ hbot (by convert h using 1; ring)
    have hU : ∀ y ∈ T.erase (-(2 * n : ℤ)), 2 - 2 * (n : ℤ) ≤ y ∧ y ≤ 2 * n - 1 := by
      intro y hy
      obtain ⟨hy₁, hyT⟩ := Finset.mem_erase.mp hy
      have := hbd y hyT
      have : y ≠ 1 - 2 * n := fun e => h₂ (e ▸ hyT)
      omega
    refine ⟨htop, h₁, h₂, hbot, (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp hS⟩
    · refine bergman_insert (bergman_insert (bergman_erase hT.1 _) ?_) ?_
      · intro y hy
        have := hU y hy
        omega
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · omega
        · have := hU y hy
          omega
    · have hTv := hT.2
      rw [value_erase hbot] at hTv
      rw [value_insert, value_insert]
      · push_cast at hTv ⊢
        linear_combination hTv - hL + e₅
      · intro h
        have := hU _ h
        omega
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · omega
        · have := hU _ h
          omega
  · obtain ⟨htop, hbot, hbd⟩ := even_facts hn hk hT
    have h₁ : (2 * n - 3 : ℤ) ∉ T := fun h => hT.1 _ h (by convert htop using 1; ring)
    have h₂ : (3 - 2 * n : ℤ) ∉ T := fun h => hT.1 _ hbot (by convert h using 1; ring)
    have hU : ∀ y ∈ T.erase (2 - 2 * n : ℤ), 4 - 2 * (n : ℤ) ≤ y ∧ y ≤ 2 * n - 2 := by
      intro y hy
      obtain ⟨hy₁, hyT⟩ := Finset.mem_erase.mp hy
      have := hbd y hyT
      have : y ≠ 3 - 2 * n := fun e => h₂ (e ▸ hyT)
      omega
    refine ⟨htop, h₁, h₂, hbot, (IsBasePhiExpansion.iff_eq_of_bergman_value ?_ ?_).mp hS⟩
    · refine bergman_insert (bergman_insert (bergman_insert (bergman_erase hT.1 _) ?_) ?_) ?_
      · intro y hy
        have := hU y hy
        omega
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · omega
        · have := hU y hy
          omega
      · intro y hy
        simp only [Finset.mem_insert] at hy
        rcases hy with rfl | rfl | hy
        · omega
        · omega
        · have := hU y hy
          omega
    · have hTv := hT.2
      rw [value_erase hbot] at hTv
      rw [value_insert, value_insert, value_insert]
      · push_cast at hTv ⊢
        linear_combination hTv - hL + e₅ + e₄
      · intro h
        have := hU _ h
        omega
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · omega
        · have := hU _ h
          omega
      · intro h
        simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · omega
        · omega
        · have := hU _ h
          omega

end MetaMathlibExt
