/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SlowANim
import Mathlib.Algebra.BigOperators.Ring.Nat
import MathlibExt.GameTheory.SlowANimGeneralReduction
import MathlibExt.GameTheory.SlowANimPlayableGraph
import MathlibExt.GameTheory.SlowANimReducedOptions

/-!
# P-positions of Slow A-Nim played on all but one stack

In Slow $A$-Nim with $A = \{n - 1\}$ on $n \ge 2$ stacks, a move removes one token from each of
$n - 1$ nonempty stacks. On the playable game graph, whose positions are the reduced positions,
the P-positions are determined by the remainder $s$ of the total number of tokens modulo
$2(n - 1)$ and by the number $o$ of stacks of odd height, which have the same parity.

## Main results

* `MetaMathlibExt.slowANimReduced_n_sub_one_isPPositionSet`: for $n \ge 2$, the reduced
  positions with $s < n - 2$ and $o \le s$, or $s = n - 2$ and $o \equiv n \pmod 2$, or
  $n - 2 < s < 2n - 3$ and $o \le 2(n - 2) - s$, form a set of P-positions of the playable game
  graph of Slow $\{n - 1\}$-Nim on $n$ stacks.
* `MetaMathlibExt.slowANimReduced_mem_pPositions_n_sub_one_iff`: for $n \ge 2$, every set of
  P-positions of that graph consists of exactly these reduced positions, and $s \equiv o \pmod 2$
  for every reduced position.

## Implementation notes

A move of the playable graph from a reduced position plays on all stacks but one, then reduces
the option. `slowANim_n_sub_one_option_of_reduced` (Lemma 5) gives $s$ and $o$ of an option that
needs no reduction, and `slowANim_n_sub_one_option_of_not_reduced` (Lemma 6) those of the
reduction of one that does; by `slowANim_generalReduction` (Lemma 4) the omitted stack is then
maximal. From a reduced position outside the pattern, the proof omits an empty stack if there is
one; otherwise, when $s \ne 2n - 3$, an even stack if there is one, and when $s = 2n - 3$, a stack
below the maximum if there is one. Uniqueness of sets of P-positions, `IsPPositionSet.eq`,
applies because every move of the playable graph lowers the total number of tokens
(`slowANimReducedGraphMove_wellFounded`).

Two supporting lemmas are public for reuse, for $n \ge 2$ and $A = \{n - 1\}$:
`slowANim_n_sub_one_one_le_of_eq_zero` (a reduced position with a nonempty stack has at most one
empty stack) and `slowANim_n_sub_one_option_cases` (the residue and the number of odd stacks of
the reduction of each option, by Lemmas 4, 5 and 6).

## References

* Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 6 and its proof (Section 4), which use
  Lemmas 4, 5 and 6 (arXiv:2404.06608v3).
-/

namespace MetaMathlibExt

namespace slowANimAllButOne

-- For `n ≥ 2` the residue modulo `2 (n - 1)` is below `2 (n - 1)`, and at most `n` stacks are odd.
private theorem residue_lt {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) :
    (∑ i, p i) % (2 * (n - 1)) < 2 * (n - 1) :=
  Nat.mod_lt _ (by omega)

private theorem oddCount_le {n : ℕ} (p : Fin n → ℕ) :
    (Finset.univ.filter fun i => Odd (p i)).card ≤ n := by
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i => Odd (p i)

-- The total, hence its residue modulo the even number `2 (n - 1)`, has the parity of the
-- number of odd stacks.
private theorem residue_mod_two {n : ℕ} (p : Fin n → ℕ) :
    (∑ i, p i) % (2 * (n - 1)) % 2 = (Finset.univ.filter fun i => Odd (p i)).card % 2 := by
  rw [Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]
  have h := Finset.even_sum_iff_even_card_odd (s := Finset.univ) p
  rw [Nat.even_iff, Nat.even_iff] at h
  omega

-- All `n` stacks are odd exactly when `n` of them are.
private theorem odd_of_oddCount_eq {n : ℕ} {p : Fin n → ℕ}
    (h : (Finset.univ.filter fun i => Odd (p i)).card = n) (i : Fin n) : Odd (p i) := by
  by_contra hi
  have hlt := Finset.card_lt_card
    (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, hi⟩ :
      (Finset.univ.filter fun i => Odd (p i)) ⊂ Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  omega

private theorem oddCount_eq_of_forall_odd {n : ℕ} {p : Fin n → ℕ} (h : ∀ i, Odd (p i)) :
    (Finset.univ.filter fun i => Odd (p i)).card = n := by
  rw [Finset.filter_true_of_mem fun i _ => h i, Finset.card_univ, Fintype.card_fin]

end slowANimAllButOne

open slowANimAllButOne

-- For `n ≥ 2`, a reduced position of Slow {n - 1}-Nim with a nonempty stack has at most one
-- empty stack: two empty stacks would leave at most `(n - 2) M` tokens, below the NIRB bound
-- `(n - 1) M`, where `M ≥ 1` is the maximum.
public theorem slowANim_n_sub_one_one_le_of_eq_zero {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℕ}
    (hp : SlowANimReduced {n - 1} p) (hpos : ∃ i, 1 ≤ p i) {z : Fin n} (hz : p z = 0)
    {i : Fin n} (hi : i ≠ z) : 1 ≤ p i := by
  by_contra h
  have hi0 : p i = 0 := by omega
  have hA : ({n - 1} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    simp only [Finset.singleton_subset_iff, Finset.mem_Icc]
    omega
  have hnirb := (slowANimReduced_iff_nirb n {n - 1} hA (Finset.singleton_nonempty _) p).mp hp
  rw [Finset.min'_singleton] at hnirb
  have hle (l : Fin n) : p l ≤ Finset.univ.sup p := Finset.le_sup (Finset.mem_univ l)
  have hbound : (∑ l, (p l + ((if l = z then Finset.univ.sup p else 0) +
      if l = i then Finset.univ.sup p else 0))) ≤ n * Finset.univ.sup p := by
    calc _ ≤ ∑ _l : Fin n, Finset.univ.sup p := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hlz : l = z
          · subst hlz
            simp [hz, Ne.symm hi]
          · by_cases hli : l = i
            · subst hli
              simp [hi0, hlz]
            · simp [hlz, hli, hle l]
      _ = n * Finset.univ.sup p := by
          rw [Finset.sum_const_nat fun _ _ => rfl, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    at hbound
  simp only [Finset.mem_univ, ite_true] at hbound
  obtain ⟨l, hl⟩ := hpos
  have hM : 1 ≤ Finset.univ.sup p := hl.trans (hle l)
  have hsplit : (n - 1) * Finset.univ.sup p + Finset.univ.sup p = n * Finset.univ.sup p := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  omega

-- Options on all stacks but one in Slow {n - 1}-Nim, for `n ≥ 2`. Let `p` be reduced, with
-- residue `s` of its total modulo `2 (n - 1)` and `o` odd stacks, let `S` be a set of `n - 1`
-- nonempty stacks, omitting the stack `j`, and let `s'` and `o'` be those of the reduction of
-- the option played on `S`. Either that option is reduced and Lemma 5 gives `s'` and `o'`, or it
-- is not, `p j` is the maximum of `p` (Lemma 4), and Lemma 6 gives the parity of `p j` and the
-- values of `s'` and `o'`, in terms of the number `a ≥ 1` of maximal stacks of `p` when
-- `s ≡ 0 mod n - 1`.
public theorem slowANim_n_sub_one_option_cases {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℕ}
    (hp : SlowANimReduced {n - 1} p) {S : Finset (Fin n)} (hS : S.card = n - 1)
    (hSp : ∀ i ∈ S, 1 ≤ p i) {j : Fin n} (hj : j ∉ S) {s o a s' o' : ℕ}
    (hs : (∑ i, p i) % (2 * (n - 1)) = s)
    (ho : (Finset.univ.filter fun i => Odd (p i)).card = o)
    (ha : (Finset.univ.filter fun i => p i = Finset.univ.sup p).card = a)
    (hs' : (∑ i, slowANimReduction {n - 1} (slowANimAfter p S) i) % (2 * (n - 1)) = s')
    (ho' : (Finset.univ.filter fun i =>
      Odd (slowANimReduction {n - 1} (slowANimAfter p S) i)).card = o') :
    (SlowANimReduced {n - 1} (slowANimAfter p S) ∧
        (s < n - 1 → s' = s + (n - 1)) ∧ (n - 1 ≤ s → s' = s - (n - 1)) ∧
        (p j % 2 = 1 → o' = n - o + 1) ∧ (p j % 2 = 0 → o' = n - o - 1)) ∨
      (¬ SlowANimReduced {n - 1} (slowANimAfter p S) ∧ p j = Finset.univ.sup p ∧
        (s < n - 1 → p j % 2 = 0) ∧ (n - 1 ≤ s → p j % 2 = 1) ∧
        (s ≠ 0 → s ≠ n - 1 → o' = n - o ∧ (s < n - 1 → s' = s + (n - 1) - 1) ∧
          (n - 1 < s → s' = s - n)) ∧
        1 ≤ a ∧ (s = 0 → a ≤ n - o ∧ a ≤ n - 2 ∧ s' = n - 1 - 1 - a ∧ o' = n - o - a) ∧
          (s = n - 1 → a ≤ o ∧ a ≤ n - 2 ∧ s' = 2 * (n - 1) - 1 - a ∧ o' = n - o + a)) := by
  have hslt : s < 2 * (n - 1) := hs ▸ residue_lt hn p
  have hall : insert j S = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hj, hS, Finset.card_univ, Fintype.card_fin]
    omega
  by_cases hred : SlowANimReduced {n - 1} (slowANimAfter p S)
  · left
    have h5 := slowANim_n_sub_one_option_of_reduced n hn p hp S hS hSp hred j hj
    rw [slowANimReduction_eq_self_of_reduced hred] at hs' ho'
    rw [hs, hs', ho', ho] at h5
    obtain ⟨h1, h2⟩ := h5
    refine ⟨hred, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h1, ite_eq_left h]
    · rw [h1, ite_eq_right (by omega)]
    · rw [h2, ite_eq_left (Nat.odd_iff.mpr h)]
    · rw [h2, ite_eq_right (by rw [Nat.odd_iff]; omega)]
  · right
    have hA : ({n - 1} : Finset ℕ) ⊆ Finset.Icc 1 n := by
      simp only [Finset.singleton_subset_iff, Finset.mem_Icc]
      omega
    have hjM : p j = Finset.univ.sup p := by
      have hgen := slowANim_generalReduction n {n - 1} hA (Finset.singleton_nonempty _) p hp S
        (by rw [hS]; exact Finset.mem_singleton_self _) hSp hred
      simp only [Finset.min'_singleton] at hgen
      rcases hgen with ⟨hlt, -⟩ | ⟨⟨i, hiM, hiS⟩, -⟩
      · omega
      · rcases Finset.mem_insert.mp (hall ▸ Finset.mem_univ i) with rfl | h
        · exact hiM
        · exact absurd h hiS
    have h6 := slowANim_n_sub_one_option_of_not_reduced n hn p hp S hS hSp hred
    dsimp only at h6
    rw [hs, ho, ha, hs', ho'] at h6
    obtain ⟨hE, hO, hne, hz⟩ := h6
    have hα : 1 ≤ a := ha ▸
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjM⟩⟩
    refine ⟨hred, hjM, fun h => ?_, fun h => ?_, fun h0 hk => ?_,
      hα, fun h0 => (hz (by rw [h0, Nat.zero_mod])).2.1 h0,
      fun hk => (hz (by rw [hk, Nat.mod_self])).2.2 hk⟩
    · rw [hjM]
      exact Nat.even_iff.mp (hE h)
    · rw [hjM]
      exact Nat.odd_iff.mp (hO h)
    · have hmod : s % (n - 1) ≠ 0 := by
        rcases Nat.lt_or_ge s (n - 1) with h | h
        · rw [Nat.mod_eq_of_lt h]
          exact h0
        · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
          omega
      obtain ⟨-, ho'', hs''⟩ := hne hmod
      refine ⟨ho'', fun h => ?_, fun h => ?_⟩
      · rw [hs'', ite_eq_left h]
      · rw [hs'', ite_eq_right (by omega)]
        omega

namespace slowANimAllButOne

-- The pattern of the P-positions, in terms of the residue `s` and the odd count `o`.
private def Cond (n s o : ℕ) : Prop :=
  (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2) ∨
    (n - 2 < s ∧ s < 2 * (n - 1) - 1 ∧ o ≤ 2 * (n - 2) - s)

-- Arithmetic of the proof of Theorem 6, for `n ≥ 2`. From a position in the pattern, an option
-- that needs no reduction (Lemma 5) is outside it; `b` is the height of the omitted stack.
private theorem not_cond_of_reduced_option {n s o s' o' b : ℕ} (hn : 2 ≤ n)
    (hslt : s < 2 * (n - 1)) (hx : Cond n s o)
    (h1 : s < n - 1 → s' = s + (n - 1)) (h2 : n - 1 ≤ s → s' = s - (n - 1))
    (h3 : b % 2 = 1 → o' = n - o + 1) (h4 : b % 2 = 0 → o' = n - o - 1) : ¬ Cond n s' o' := by
  unfold Cond at *
  have ho' : n - o - 1 ≤ o' := by
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · rw [h4 hb]
    · rw [h3 hb]
      omega
  rcases Nat.lt_or_ge s (n - 1) with hs | hs
  · have := h1 hs
    omega
  · have := h2 hs
    omega

-- From a position in the pattern, the reduction of an option that needs one (Lemma 6) is outside
-- it; `b` is the height of the omitted stack, which is maximal, and `a` is the number of maximal
-- stacks.
private theorem not_cond_of_not_reduced_option {n s o s' o' a b : ℕ} (hn : 2 ≤ n)
    (hslt : s < 2 * (n - 1)) (hole : o ≤ n) (hx : Cond n s o)
    (hE : s < n - 1 → b % 2 = 0) (hon : o = n → b % 2 = 1)
    (hne : s ≠ 0 → s ≠ n - 1 → o' = n - o ∧ (s < n - 1 → s' = s + (n - 1) - 1) ∧
      (n - 1 < s → s' = s - n))
    (ha : 1 ≤ a) (h0 : s = 0 → a ≤ n - o ∧ a ≤ n - 2 ∧ s' = n - 1 - 1 - a ∧ o' = n - o - a)
    (hk : s = n - 1 → a ≤ o ∧ a ≤ n - 2 ∧ s' = 2 * (n - 1) - 1 - a ∧ o' = n - o + a) :
    ¬ Cond n s' o' := by
  unfold Cond at *
  by_cases hs0 : s = 0
  · obtain ⟨-, h2, h3, h4⟩ := h0 hs0
    omega
  by_cases hsk : s = n - 1
  · obtain ⟨-, h2, h3, h4⟩ := hk hsk
    omega
  obtain ⟨h1, h2, h3⟩ := hne hs0 hsk
  rcases Nat.lt_or_ge s (n - 1) with hs | hs
  · have := h2 hs
    have := hE hs
    omega
  · have := h3 (by omega)
    omega

-- For `n ≥ 2`, `s < 2 (n - 1)` and `s ≡ o (mod 2)`, outside the pattern `s` is at most `n - 3`
-- with `o ≥ s + 2`, or between `n - 1` and `2n - 4` with `o ≥ 2n - 2 - s`, or `s = 2n - 3`: for
-- `s = n - 2` the parity puts `(s, o)` in the pattern.
private theorem region_of_not_cond {n s o : ℕ} (hn : 2 ≤ n) (hslt : s < 2 * (n - 1))
    (hpar : s % 2 = o % 2) (hx : ¬ Cond n s o) :
    (s + 3 ≤ n ∧ s + 2 ≤ o) ∨ (n ≤ s + 1 ∧ s + 4 ≤ 2 * n ∧ 2 * n ≤ s + o + 2) ∨
      s + 3 = 2 * n := by
  unfold Cond at hx
  push Not at hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  rcases Nat.lt_or_ge s (n - 2) with h | h
  · have := hx1 h
    left
    omega
  · rcases Nat.lt_or_ge (n - 2) s with h' | h'
    · rcases Nat.lt_or_ge s (2 * (n - 1) - 1) with h'' | h''
      · have := hx3 h' h''
        right
        left
        omega
      · right
        right
        omega
    · exact absurd (by omega : o % 2 = n % 2) (hx2 (by omega))

-- A position outside the pattern, with the omitted stack, of height `b`, chosen as in the proof
-- of Theorem 6, has an option in the pattern if that option needs no reduction (Lemma 5)...
private theorem cond_of_reduced_option {n s o s' o' b : ℕ} (hn : 2 ≤ n)
    (hpar : s % 2 = o % 2) (hpar' : s' % 2 = o' % 2)
    (hreg : (s + 3 ≤ n ∧ s + 2 ≤ o) ∨ (n ≤ s + 1 ∧ s + 4 ≤ 2 * n ∧ 2 * n ≤ s + o + 2) ∨
      s + 3 = 2 * n)
    (hchoice : (s + 3 ≠ 2 * n ∧ o < n ∧ b % 2 = 0) ∨ (s + 3 ≠ 2 * n ∧ o = n ∧ b % 2 = 1) ∨
      s + 3 = 2 * n)
    (h1 : s < n - 1 → s' = s + (n - 1)) (h2 : n - 1 ≤ s → s' = s - (n - 1))
    (h3 : b % 2 = 1 → o' = n - o + 1) (h4 : b % 2 = 0 → o' = n - o - 1) : Cond n s' o' := by
  unfold Cond
  rcases hreg with ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | hr
  · have hs' := h1 (by omega)
    rcases hchoice with ⟨-, hlt, hb⟩ | ⟨-, hon, hb⟩ | hC
    · have ho' := h4 hb
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · have ho' := h3 hb
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · omega
  · have hs' := h2 (by omega)
    rcases hchoice with ⟨-, hlt, hb⟩ | ⟨-, hon, hb⟩ | hC
    · have ho' := h4 hb
      exact Or.inl ⟨by omega, by omega⟩
    · have ho' := h3 hb
      exact Or.inl ⟨by omega, by omega⟩
    · omega
  · have hs' := h2 (by omega)
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)

-- ... and also if it needs reduction (Lemma 6). With `s = 2n - 3`, reduction is needed only
-- when every stack is maximal and odd.
private theorem cond_of_not_reduced_option {n s o s' o' a b : ℕ} (hn : 2 ≤ n)
    (hpar : s % 2 = o % 2)
    (hreg : (s + 3 ≤ n ∧ s + 2 ≤ o) ∨ (n ≤ s + 1 ∧ s + 4 ≤ 2 * n ∧ 2 * n ≤ s + o + 2) ∨
      s + 3 = 2 * n)
    (hchoice : (s + 3 ≠ 2 * n ∧ o < n ∧ b % 2 = 0) ∨ (s + 3 ≠ 2 * n ∧ o = n ∧ b % 2 = 1) ∨
      (s + 3 = 2 * n ∧ o = n))
    (hE : s < n - 1 → b % 2 = 0) (hO : n - 1 ≤ s → b % 2 = 1)
    (hne : s ≠ 0 → s ≠ n - 1 → o' = n - o ∧ (s < n - 1 → s' = s + (n - 1) - 1) ∧
      (n - 1 < s → s' = s - n))
    (ha : 1 ≤ a) (h0 : s = 0 → a ≤ n - o ∧ a ≤ n - 2 ∧ s' = n - 1 - 1 - a ∧ o' = n - o - a)
    (hk : s = n - 1 → a ≤ o ∧ a ≤ n - 2 ∧ s' = 2 * (n - 1) - 1 - a ∧ o' = n - o + a) :
    Cond n s' o' := by
  unfold Cond
  rcases hreg with ⟨hr1, hr2⟩ | ⟨hr1, hr2, hr3⟩ | hr
  · rcases hchoice with ⟨-, hlt, hb⟩ | ⟨-, hon, hb⟩ | ⟨hC, -⟩
    · by_cases hs0 : s = 0
      · obtain ⟨h1, h2, h3, h4⟩ := h0 hs0
        exact Or.inl ⟨by omega, by omega⟩
      · obtain ⟨ho', hs', -⟩ := hne hs0 (by omega)
        have := hs' (by omega)
        exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · have := hE (by omega)
      omega
    · omega
  · rcases hchoice with ⟨-, hlt, hb⟩ | ⟨-, hon, hb⟩ | ⟨hC, -⟩
    · have := hO (by omega)
      omega
    · obtain ⟨ho', -, hs'⟩ := hne (by omega) (by omega)
      have := hs' (by omega)
      exact Or.inl ⟨by omega, by omega⟩
    · omega
  · rcases hchoice with ⟨hC, -⟩ | ⟨hC, -⟩ | ⟨-, hon⟩
    · omega
    · omega
    · by_cases hn2 : n = 2
      · subst hn2
        obtain ⟨-, h2, -⟩ := hk (by omega)
        omega
      · obtain ⟨ho', -, hs'⟩ := hne (by omega) (by omega)
        have := hs' (by omega)
        exact Or.inl ⟨by omega, by omega⟩

-- For `n ≥ 2`, no move of the playable graph of Slow {n - 1}-Nim joins two positions of the
-- pattern.
private theorem not_cond_of_move {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℕ}
    (hp : SlowANimReduced {n - 1} p) (hq : q ∈ slowANimMoves {n - 1} p)
    (hx : Cond n ((∑ i, p i) % (2 * (n - 1))) (Finset.univ.filter fun i => Odd (p i)).card) :
    ¬ Cond n ((∑ i, slowANimReduction {n - 1} q i) % (2 * (n - 1)))
      (Finset.univ.filter fun i => Odd (slowANimReduction {n - 1} q i)).card := by
  obtain ⟨S, hSmem, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨-, -, hScard, hSp⟩ := Finset.mem_filter.mp hSmem
  rw [Finset.mem_singleton] at hScard
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at hScard
    omega
  generalize hs : (∑ i, p i) % (2 * (n - 1)) = s at hx
  generalize ho : (Finset.univ.filter fun i => Odd (p i)).card = o at hx
  generalize hs' : (∑ i, slowANimReduction {n - 1} (slowANimAfter p S) i) %
    (2 * (n - 1)) = s'
  generalize ho' : (Finset.univ.filter fun i =>
    Odd (slowANimReduction {n - 1} (slowANimAfter p S) i)).card = o'
  have hslt : s < 2 * (n - 1) := hs ▸ residue_lt hn p
  have hole : o ≤ n := ho ▸ oddCount_le p
  have hon : o = n → p j % 2 = 1 := fun h =>
    Nat.odd_iff.mp (odd_of_oddCount_eq (ho.trans h) j)
  rcases slowANim_n_sub_one_option_cases hn hp hScard hSp hj hs ho rfl hs' ho' with
    ⟨-, h1, h2, h3, h4⟩ | ⟨-, -, hE, -, hne, ha, h0, hk⟩
  · exact not_cond_of_reduced_option hn hslt hx h1 h2 h3 h4
  · exact not_cond_of_not_reduced_option hn hslt hole hx hE hon hne ha h0 hk

-- For `n ≥ 2`, every reduced position outside the pattern has a move of the playable graph of
-- Slow {n - 1}-Nim into it.
private theorem exists_move_cond {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℕ}
    (hp : SlowANimReduced {n - 1} p)
    (hx : ¬ Cond n ((∑ i, p i) % (2 * (n - 1))) (Finset.univ.filter fun i => Odd (p i)).card) :
    ∃ q ∈ slowANimMoves {n - 1} p,
      Cond n ((∑ i, slowANimReduction {n - 1} q i) % (2 * (n - 1)))
        (Finset.univ.filter fun i => Odd (slowANimReduction {n - 1} q i)).card := by
  generalize hs : (∑ i, p i) % (2 * (n - 1)) = s at hx
  generalize ho : (Finset.univ.filter fun i => Odd (p i)).card = o at hx
  have hslt : s < 2 * (n - 1) := hs ▸ residue_lt hn p
  have hole : o ≤ n := ho ▸ oddCount_le p
  have hpar : s % 2 = o % 2 := hs ▸ ho ▸ residue_mod_two p
  have hpos : ∃ i, 1 ≤ p i := by
    by_contra! h
    have h0 (i : Fin n) : p i = 0 := by
      have := h i
      omega
    have hs0 : s = 0 := by
      rw [← hs]
      simp [h0]
    have ho0 : o = 0 := by
      rw [← ho]
      simp [h0]
    apply hx
    unfold Cond
    omega
  have hM1 : 1 ≤ Finset.univ.sup p := by
    obtain ⟨i, hi⟩ := hpos
    exact hi.trans (Finset.le_sup (Finset.mem_univ i))
  -- The stack to omit: an empty stack if there is one (the only legal choice); otherwise, when
  -- `s ≠ 2n - 3`, an even stack if there is one and any stack if not, and when `s = 2n - 3`, a
  -- stack below the maximum if there is one and any stack if not.
  obtain ⟨j, hlegal, hchoice⟩ : ∃ j : Fin n, (∀ i, i ≠ j → 1 ≤ p i) ∧
      ((s + 3 ≠ 2 * n ∧ o < n ∧ p j % 2 = 0) ∨ (s + 3 ≠ 2 * n ∧ o = n) ∨
        (s + 3 = 2 * n ∧ (p j = 0 ∨ p j ≠ Finset.univ.sup p ∨ ∀ i, p i = p j))) := by
    by_cases hz : ∃ z, p z = 0
    · obtain ⟨z, hz⟩ := hz
      refine ⟨z, fun i hi => slowANim_n_sub_one_one_le_of_eq_zero hn hp hpos hz hi, ?_⟩
      by_cases hC : s + 3 = 2 * n
      · exact Or.inr (Or.inr ⟨hC, Or.inl hz⟩)
      · refine Or.inl ⟨hC, ?_, by rw [hz]⟩
        by_contra hlt
        have hodd := odd_of_oddCount_eq (ho.trans (by omega)) z
        rw [hz] at hodd
        exact (by decide : ¬ Odd (0 : ℕ)) hodd
    · push Not at hz
      have hlegal (j : Fin n) : ∀ i, i ≠ j → 1 ≤ p i := fun i _ =>
        Nat.one_le_iff_ne_zero.mpr (hz i)
      by_cases hC : s + 3 = 2 * n
      · by_cases hm : ∃ j, p j ≠ Finset.univ.sup p
        · obtain ⟨j, hj⟩ := hm
          exact ⟨j, hlegal j, Or.inr (Or.inr ⟨hC, Or.inr (Or.inl hj)⟩)⟩
        · push Not at hm
          exact ⟨⟨0, by omega⟩, hlegal _,
            Or.inr (Or.inr ⟨hC, Or.inr (Or.inr fun i => (hm i).trans (hm _).symm)⟩)⟩
      · by_cases hon : o = n
        · exact ⟨⟨0, by omega⟩, hlegal _, Or.inr (Or.inl ⟨hC, hon⟩)⟩
        · obtain ⟨j, hj⟩ : ∃ j, ¬ Odd (p j) := by
            by_contra! h
            exact hon (ho.symm.trans (oddCount_eq_of_forall_odd h))
          refine ⟨j, hlegal j, Or.inl ⟨hC, by omega, ?_⟩⟩
          rw [Nat.not_odd_iff_even, Nat.even_iff] at hj
          exact hj
  have hjS : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hScard : (Finset.univ.erase j).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hSp : ∀ i ∈ Finset.univ.erase j, 1 ≤ p i := fun i hi =>
    hlegal i (Finset.ne_of_mem_erase hi)
  refine ⟨slowANimAfter p (Finset.univ.erase j), ?_, ?_⟩
  · simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter]
    refine ⟨_, ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), ?_, hSp⟩, rfl⟩
    rw [hScard]
    exact Finset.mem_singleton_self _
  generalize hs' : (∑ i, slowANimReduction {n - 1} (slowANimAfter p (Finset.univ.erase j)) i) %
    (2 * (n - 1)) = s'
  generalize ho' : (Finset.univ.filter fun i =>
    Odd (slowANimReduction {n - 1} (slowANimAfter p (Finset.univ.erase j)) i)).card = o'
  have hpar' : s' % 2 = o' % 2 := hs' ▸ ho' ▸ residue_mod_two _
  have hon : o = n → p j % 2 = 1 := fun h =>
    Nat.odd_iff.mp (odd_of_oddCount_eq (ho.trans h) j)
  have hreg := region_of_not_cond hn hslt hpar hx
  rcases slowANim_n_sub_one_option_cases hn hp hScard hSp hjS hs ho rfl hs' ho' with
    ⟨-, h1, h2, h3, h4⟩ | ⟨-, hjM, hE, hO, hne, ha, h0, hk⟩
  · refine cond_of_reduced_option hn hpar hpar' hreg ?_ h1 h2 h3 h4
    rcases hchoice with h | ⟨hC, hall⟩ | ⟨hC, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hC, hall, hon hall⟩)
    · exact Or.inr (Or.inr hC)
  · refine cond_of_not_reduced_option hn hpar hreg ?_ hE hO hne ha h0 hk
    rcases hchoice with h | ⟨hC, hall⟩ | ⟨hC, hj0 | hjne | hall⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hC, hall, hon hall⟩)
    · omega
    · exact absurd hjM hjne
    · have hodd : p j % 2 = 1 := hO (by omega)
      refine Or.inr (Or.inr ⟨hC, ho.symm.trans (oddCount_eq_of_forall_odd fun i => ?_)⟩)
      rw [hall i]
      exact Nat.odd_iff.mpr hodd

end slowANimAllButOne

/-- **A kernel for the playable graph of Slow $\{n-1\}$-Nim.** Let $n \ge 2$ and $A = \{n - 1\}$.
For a reduced position $q$ of Slow $A$-Nim on $n$ stacks, let $s$ be the remainder of
$\sum_i q_i$ modulo $2(n - 1)$ and let $o$ be the number of stacks of $q$ of odd height. The set
of reduced positions $q$ with $s < n - 2$ and $o \le s$, or $s = n - 2$ and $o \equiv n \pmod 2$,
or $n - 2 < s < 2n - 3$ and $o \le 2(n - 2) - s$, is a set of P-positions of the playable game
graph of Slow $A$-Nim on $n$ stacks: no move of that graph joins two of its elements, and every
reduced position outside it has a move into it.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 6 and its proof. -/
public theorem slowANimReduced_n_sub_one_isPPositionSet (n : ℕ) (hn : 2 ≤ n) :
    IsPPositionSet (SlowANimReducedGraphMove {n - 1})
      {q : {p : Fin n → ℕ // SlowANimReduced {n - 1} p} |
        let s := (∑ i, q.1 i) % (2 * (n - 1))
        let o := (Finset.univ.filter fun i => Odd (q.1 i)).card
        (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2) ∨
          (n - 2 < s ∧ s < 2 * (n - 1) - 1 ∧ o ≤ 2 * (n - 2) - s)} := by
  have hA : ({n - 1} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    simp only [Finset.singleton_subset_iff, Finset.mem_Icc]
    omega
  constructor
  · rintro ⟨p, hp⟩ ⟨y, hy⟩ hx ⟨q, hq, rfl⟩ hyC
    exact not_cond_of_move hn hp hq hx hyC
  · rintro ⟨p, hp⟩ hx
    obtain ⟨q, hq, hcond⟩ := exists_move_cond hn hp hx
    exact ⟨⟨slowANimReduction {n - 1} q, slowANimReduced_slowANimReduction hA q⟩,
      ⟨q, hq, rfl⟩, hcond⟩

/-- **P-positions of the reduced game of Slow $\{n-1\}$-Nim.** Let $n \ge 2$ and $A = \{n - 1\}$,
and let $\tilde P$ be a set of P-positions of the playable game graph of Slow $A$-Nim on $n$
stacks: no move of that graph joins two elements of $\tilde P$, and every reduced position
outside $\tilde P$ has a move into $\tilde P$. For a reduced position $q$, let $s$ be the
remainder of $\sum_i q_i$ modulo $2(n - 1)$ and let $o$ be the number of stacks of $q$ of odd
height. Then $s$ and $o$ have the same parity, and $q \in \tilde P$ if and only if $s < n - 2$
and $o \le s$, or $s = n - 2$ and $o \equiv n \pmod 2$, or $n - 2 < s < 2n - 3$ and
$o \le 2(n - 2) - s$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 6. -/
public theorem slowANimReduced_mem_pPositions_n_sub_one_iff (n : ℕ) (hn : 2 ≤ n)
    {P : Set {p : Fin n → ℕ // SlowANimReduced {n - 1} p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove {n - 1}) P)
    (q : {p : Fin n → ℕ // SlowANimReduced {n - 1} p}) :
    let s := (∑ i, q.1 i) % (2 * (n - 1))
    let o := (Finset.univ.filter fun i => Odd (q.1 i)).card
    s % 2 = o % 2 ∧
      (q ∈ P ↔ (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2) ∨
        (n - 2 < s ∧ s < 2 * (n - 1) - 1 ∧ o ≤ 2 * (n - 2) - s)) := by
  refine ⟨residue_mod_two q.1, ?_⟩
  rw [hP.eq (slowANimReducedGraphMove_wellFounded _)
    (slowANimReduced_n_sub_one_isPPositionSet n hn)]
  rfl

end MetaMathlibExt
