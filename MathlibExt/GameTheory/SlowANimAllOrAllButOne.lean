/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SlowANim
import MathlibExt.Combinatorics.SlowANimIsPPositionSetExtend
import MathlibExt.GameTheory.SlowANimGeneralReduction
import MathlibExt.GameTheory.SlowANimPlayableGraph
import all MathlibExt.GameTheory.SlowANimReducedOptions
import MathlibExt.GameTheory.SlowANimReductionCap
import all MathlibExt.GameTheory.SlowANimAllButOne

/-!
# P-positions of Slow A-Nim played on all stacks or all but one

In Slow $A$-Nim with $A = \{n - 1, n\}$ on $n \ge 2$ stacks, a move removes one token from each
of $n - 1$ or $n$ nonempty stacks. On the playable game graph, whose positions are the reduced
positions, the P-positions are determined by the remainder $s$ of the total number of tokens
modulo $2n - 2$ and by the number $o$ of stacks of odd height: they are those of Slow
$\{n - 1\}$-Nim (`MathlibExt.GameTheory.SlowANimAllButOne`) except the positions with
$s = n - 2$ and $o = n$.

## Main results

* `MetaMathlibExt.slowANimReduced_n_sub_one_n_isPPositionSet`: for $n \ge 2$, the reduced
  positions with $s < n - 2$ and $o \le s$, or $s = n - 2$, $o \equiv n \pmod 2$ and $o \ne n$,
  or $n - 2 < s < 2n - 3$ and $o \le 2(n - 2) - s$, form a set of P-positions of the playable
  game graph of Slow $\{n - 1, n\}$-Nim on $n$ stacks.
* `MetaMathlibExt.slowANimReduced_mem_pPositions_n_sub_one_n_iff`: for $n \ge 2$, every set of
  P-positions of that graph consists of exactly these reduced positions, and $s \equiv o \pmod 2$
  for every reduced position.

## Implementation notes

As in the source, the proof applies Proposition 7 (`isPPositionSet_extend`) to the moves on
$n - 1$ stacks, whose P-positions Theorem 6 gives
(`slowANimReduced_n_sub_one_isPPositionSet`), the added moves on all stacks, and the set $Q$ of
the positions with $s = n - 2$ and $o = n$. For $n \ge 2$ both games have the same reduced
positions, by the NIRB criterion (Theorem 4), as their least move size is $n - 1$, hence the same
reductions (`slowANimReduction_eq_of_reduced_iff`), and Theorem 6 carries over to the reduced
positions of Slow $\{n - 1, n\}$-Nim along `IsPPositionSet.preimage`. For $n \ge 2$, a move on all
stacks from a reduced position needs reduction only when the total is $(n - 1)$ times the largest
height, by Lemma 4 (`slowANim_generalReduction`), and its reduction is then that of the move that
omits a maximal stack, so it is a move of Slow $\{n - 1\}$-Nim in the playable graph.

For $n = 2$, the source's argument for condition 3 of Proposition 7, that playing on all stacks
from a position with $s = n - 2$ and $o = n$ needs no reduction as $s \notin \{0, n - 1\}$, does not
apply, as $n - 2 = 0$; the proof rules that reduction out separately: the total would equal the
largest height, although both stacks are nonempty.

## References

* Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 8 and its proof (Section 5), which use
  Proposition 7, Theorem 6 and Lemmas 4, 5 and 6 (arXiv:2404.06608v3).
-/

namespace MetaMathlibExt

open slowANimAllButOne

namespace slowANimAllOrAllButOne

-- For `n ≥ 2`, `{n - 1} ⊆ {1, …, n}`.
private theorem subset_n_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ({n - 1} : Finset ℕ) ⊆ Finset.Icc 1 n := by
  simp only [Finset.singleton_subset_iff, Finset.mem_Icc]
  omega

-- For `n ≥ 2`, `{n - 1, n} ⊆ {1, …, n}`, and its least element is `n - 1`.
private theorem subset_n_sub_one_n {n : ℕ} (hn : 2 ≤ n) :
    ({n - 1, n} : Finset ℕ) ⊆ Finset.Icc 1 n ∧
      ({n - 1, n} : Finset ℕ).min' (Finset.insert_nonempty _ _) = n - 1 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    omega
  · rw [Finset.min'_insert _ _ (Finset.singleton_nonempty _), Finset.min'_singleton]
    omega

-- For `n ≥ 2`, the NIRB criterion (Theorem 4, `slowANimReduced_iff_nirb`) for Slow {n - 1}-Nim.
private theorem reduced_iff_nirb {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℕ) :
    SlowANimReduced {n - 1} v ↔ (n - 1) * Finset.univ.sup v ≤ ∑ i, v i := by
  simpa using
    slowANimReduced_iff_nirb n {n - 1} (subset_n_sub_one hn) (Finset.singleton_nonempty _) v

-- For `n ≥ 2`, Slow {n - 1, n}-Nim and Slow {n - 1}-Nim have the same reduced positions, by the
-- NIRB criterion, as both least move sizes are `n - 1`.
private theorem reduced_n_sub_one_n_iff {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) :
    SlowANimReduced {n - 1, n} p ↔ SlowANimReduced {n - 1} p := by
  obtain ⟨hB, hmin⟩ := subset_n_sub_one_n hn
  rw [slowANimReduced_iff_nirb n _ hB (Finset.insert_nonempty _ _), hmin, reduced_iff_nirb hn]

-- For `n ≥ 2`, hence the same reductions (`slowANimReduction_eq_of_reduced_iff`).
private theorem reduction_n_sub_one_n {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) :
    slowANimReduction {n - 1, n} p = slowANimReduction {n - 1} p :=
  slowANimReduction_eq_of_reduced_iff (subset_n_sub_one_n hn).1 (subset_n_sub_one hn)
    (reduced_n_sub_one_n_iff hn) p

-- For `n ≥ 1`, a move of Slow {n - 1, n}-Nim plays on `n - 1` stacks, as in Slow {n - 1}-Nim, or
-- on all `n` stacks, all of them nonempty.
private theorem mem_moves_n_sub_one_n_iff {n : ℕ} (hn : 1 ≤ n) {p q : Fin n → ℕ} :
    q ∈ slowANimMoves {n - 1, n} p ↔
      q ∈ slowANimMoves {n - 1} p ∨ ((∀ i, 1 ≤ p i) ∧ q = slowANimAfter p Finset.univ) := by
  simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨S, ⟨hne, hcard | hcard, hpos⟩, rfl⟩
    · exact Or.inl ⟨S, ⟨hne, hcard, hpos⟩, rfl⟩
    · obtain rfl : S = Finset.univ :=
        Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hcard)
      exact Or.inr ⟨fun i => hpos i (Finset.mem_univ i), rfl⟩
  · rintro (⟨S, ⟨hne, hcard, hpos⟩, rfl⟩ | ⟨hpos, rfl⟩)
    · exact ⟨S, ⟨hne, Or.inl hcard, hpos⟩, rfl⟩
    · exact ⟨Finset.univ, ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩,
        Or.inr (by rw [Finset.card_univ, Fintype.card_fin]), fun i _ => hpos i⟩, rfl⟩

-- All stacks but `j` are `n - 1` stacks.
private theorem card_univ_erase {n : ℕ} (j : Fin n) : (Finset.univ.erase j).card = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

-- For `n ≥ 2`, playing on all stacks but `j`, each of them nonempty, is a move of
-- Slow {n - 1}-Nim.
private theorem erase_mem_moves {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℕ} (j : Fin n)
    (hp : ∀ i ∈ Finset.univ.erase j, 1 ≤ p i) :
    slowANimAfter p (Finset.univ.erase j) ∈ slowANimMoves {n - 1} p := by
  have hS := card_univ_erase j
  simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter]
  refine ⟨_, ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega), ?_, hp⟩, rfl⟩
  rw [hS]
  exact Finset.mem_singleton_self _

-- Playing on all stacks takes one token from each nonempty stack, as `lower` of
-- `SlowANimReducedOptions` does.
private theorem after_univ_eq {n : ℕ} (p : Fin n → ℕ) : slowANimAfter p Finset.univ = lower p := by
  funext i
  simp [slowANimAfter, lower]

-- With every stack nonempty, playing on all `n` stacks removes `n` tokens
-- (`sum_slowANimAfter_add_card`) and changes the parity of every stack (`lower_odds` of
-- `SlowANimReducedOptions`).
private theorem sum_after_univ {n : ℕ} {p : Fin n → ℕ} (hpos : ∀ i, 1 ≤ p i) :
    (∑ i, slowANimAfter p Finset.univ i) + n = ∑ i, p i := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    sum_slowANimAfter_add_card p Finset.univ fun i _ => hpos i

private theorem oddCount_after_univ {n : ℕ} {p : Fin n → ℕ} (hpos : ∀ i, 1 ≤ p i) :
    (Finset.univ.filter fun i => Odd (slowANimAfter p Finset.univ i)).card =
      n - (Finset.univ.filter fun i => Odd (p i)).card := by
  rw [after_univ_eq]
  exact lower_odds hpos

-- For `n ≥ 2` and every stack nonempty, the residue and the number of odd stacks after playing on
-- all stacks.
private theorem after_univ_facts {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℕ} (hpos : ∀ i, 1 ≤ p i)
    {s o s' o' : ℕ} (hs : (∑ i, p i) % (2 * (n - 1)) = s)
    (ho : (Finset.univ.filter fun i => Odd (p i)).card = o)
    (hs' : (∑ i, slowANimAfter p Finset.univ i) % (2 * (n - 1)) = s')
    (ho' : (Finset.univ.filter fun i => Odd (slowANimAfter p Finset.univ i)).card = o') :
    (s < n → s' = s + n - 2) ∧ (n ≤ s → s' = s - n) ∧ o' = n - o := by
  have hloss : ((∑ i, slowANimAfter p Finset.univ i) + n) % (2 * (n - 1)) = s := by
    rw [sum_after_univ hpos]
    exact hs
  have hslt : s < 2 * (n - 1) := hs ▸ Nat.mod_lt _ (by omega)
  refine ⟨fun hlt => ?_, fun hle => ?_, ?_⟩
  · rw [← hs']
    exact residue_after_loss hloss (by omega) (Or.inr (by omega))
  · rw [← hs']
    exact residue_after_loss hloss (by omega) (Or.inl (by omega))
  · rw [← ho', ← ho, oddCount_after_univ hpos]

-- For `n ≥ 2` and a reduced position `p` of Slow {n - 1}-Nim with every stack nonempty, if the
-- option played on all stacks is not reduced, then the total of `p` is `(n - 1) M`, where `M` is
-- its maximum: case (R1) of Lemma 4 (`slowANim_generalReduction`) for `A = {n - 1, n}`, which
-- the source applies here.
private theorem total_of_not_reduced {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℕ}
    (hp : SlowANimReduced {n - 1} p) (hpos : ∀ i, 1 ≤ p i)
    (hq : ¬ SlowANimReduced {n - 1} (slowANimAfter p Finset.univ)) :
    ∑ i, p i = (n - 1) * Finset.univ.sup p := by
  obtain ⟨hB, hmin⟩ := subset_n_sub_one_n hn
  have h := slowANim_generalReduction n {n - 1, n} hB (Finset.insert_nonempty _ _) p
    ((reduced_n_sub_one_n_iff hn p).mpr hp) Finset.univ
    (by simp) (fun i _ => hpos i) (by rwa [reduced_n_sub_one_n_iff hn])
  rw [hmin, Finset.card_univ, Fintype.card_fin] at h
  rcases h with ⟨-, -, h1, h2⟩ | ⟨⟨i, -, hi⟩, -⟩
  · omega
  · exact absurd (Finset.mem_univ i) hi

-- For `n ≥ 2` and a reduced position `p` of Slow {n - 1}-Nim with every stack nonempty, if the
-- option played on all stacks is not reduced, then its reduction is also that of the option that
-- omits a maximal stack, a move of Slow {n - 1}-Nim: both chop at `M - 2` (Lemmas 3 and 6).
private theorem reduction_of_not_reduced {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℕ}
    (hp : SlowANimReduced {n - 1} p) (hpos : ∀ i, 1 ≤ p i)
    (hq : ¬ SlowANimReduced {n - 1} (slowANimAfter p Finset.univ)) :
    ∃ q ∈ slowANimMoves {n - 1} p,
      slowANimReduction {n - 1} (slowANimAfter p Finset.univ) = slowANimReduction {n - 1} q := by
  have hA := subset_n_sub_one hn
  have htot := total_of_not_reduced hn hp hpos hq
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
  have hle (i : Fin n) : p i ≤ Finset.univ.sup p := Finset.le_sup (Finset.mem_univ i)
  have hS := card_univ_erase j
  have hSp : ∀ i ∈ Finset.univ.erase j, 1 ≤ p i := fun i _ => hpos i
  have hjS : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hred' : ¬ SlowANimReduced {n - 1} (slowANimAfter p (Finset.univ.erase j)) := by
    rw [reduced_iff_nirb hn]
    have hsum' := sum_slowANimAfter_add_card p _ hSp
    rw [hS] at hsum'
    have hjq : slowANimAfter p (Finset.univ.erase j) j = Finset.univ.sup p := by
      simp only [slowANimAfter, hjS, ite_false, hj]
    have hsup' : Finset.univ.sup p ≤ Finset.univ.sup (slowANimAfter p (Finset.univ.erase j)) :=
      hjq ▸ Finset.le_sup (Finset.mem_univ j)
    have := Nat.mul_le_mul_left (n - 1) hsup'
    omega
  have h6 := slowANim_n_sub_one_option_of_not_reduced n hn p hp _ hS hSp hred'
  dsimp only at h6
  have hmod : (∑ i, p i) % (2 * (n - 1)) % (n - 1) = 0 := by
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), htot, Nat.mul_mod_right]
  have hr' := (h6.2.2.2 hmod).1
  refine ⟨_, erase_mem_moves hn j hSp, ?_⟩
  rw [hr']
  have hcap : (fun i => min (slowANimAfter p Finset.univ i) (Finset.univ.sup p - 2)) =
      fun i => if p i = Finset.univ.sup p then p i - 2 else p i - 1 := by
    funext i
    have := hle i
    simp only [slowANimAfter, Finset.mem_univ, ite_true]
    split_ifs <;> omega
  have hsupq : Finset.univ.sup (slowANimAfter p Finset.univ) ≤ Finset.univ.sup p - 1 := by
    apply Finset.sup_le
    intro i _
    have := hle i
    simp only [slowANimAfter, Finset.mem_univ, ite_true]
    omega
  have hsupq' : Finset.univ.sup p - 1 ≤ Finset.univ.sup (slowANimAfter p Finset.univ) := by
    have h : slowANimAfter p Finset.univ j = Finset.univ.sup p - 1 := by
      simp only [slowANimAfter, Finset.mem_univ, ite_true, hj]
    exact h ▸ Finset.le_sup (Finset.mem_univ j)
  rw [slowANimReduction_eq_min n {n - 1} hA _ (Finset.univ.sup p - 2) (by omega)
    (by rw [hcap, ← hr']; exact slowANimReduced_slowANimReduction hA _)]
  · exact hcap
  · intro m hm htop
    have hm1 : m = Finset.univ.sup p - 1 := by omega
    have hfull :
        (fun i => min (slowANimAfter p Finset.univ i) m) = slowANimAfter p Finset.univ := by
      funext i
      have := hle i
      simp only [slowANimAfter, Finset.mem_univ, ite_true]
      omega
    rw [hfull]
    exact hq

-- With every stack nonempty, the total is at least any stack plus `n - 1`.
private theorem le_sum_of_pos {n : ℕ} {p : Fin n → ℕ} (hpos : ∀ i, 1 ≤ p i) (j : Fin n) :
    p j + (n - 1) ≤ ∑ i, p i := by
  rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ j)]
  have h : ∑ i ∈ Finset.univ.erase j, 1 ≤ ∑ i ∈ Finset.univ.erase j, p i :=
    Finset.sum_le_sum fun i _ => hpos i
  rw [Finset.sum_const_nat fun _ _ => rfl, card_univ_erase, Nat.mul_one] at h
  omega

-- Arithmetic of condition 1 of the proof of Theorem 8, for `n ≥ 2`: from a position in the
-- pattern (that of Theorem 6 without `(n - 2, n)`), an option played on all stacks that needs no
-- reduction is outside it.
private theorem not_cond_of_after_univ {n s o s' o' : ℕ} (hn : 2 ≤ n) (hslt : s < 2 * (n - 1))
    (hole : o ≤ n) (hx : Cond n s o ∧ ¬ (s = n - 2 ∧ o = n))
    (h1 : s < n → s' = s + n - 2) (h2 : n ≤ s → s' = s - n) (h3 : o' = n - o) :
    ¬ (Cond n s' o' ∧ ¬ (s' = n - 2 ∧ o' = n)) := by
  unfold Cond at *
  rcases Nat.lt_or_ge s n with hs | hs
  · have := h1 hs
    omega
  · have := h2 hs
    omega

-- Condition 2, for `n ≥ 2`: if the reduction of a move of Slow {n - 1}-Nim from a reduced position
-- has `s = n - 2` and `o = n`, then the position has `s = 2n - 3` and `o = 1`, the move needs no
-- reduction and omits the odd stack, and omitting an even stack instead leads to `s = o = n - 2`,
-- in the pattern.
private theorem exists_move_of_move_to_q {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℕ}
    (hp : SlowANimReduced {n - 1} p) (hq : q ∈ slowANimMoves {n - 1} p)
    (hQ : (∑ i, slowANimReduction {n - 1} q i) % (2 * (n - 1)) = n - 2 ∧
      (Finset.univ.filter fun i => Odd (slowANimReduction {n - 1} q i)).card = n) :
    ∃ q' ∈ slowANimMoves {n - 1} p,
      Cond n ((∑ i, slowANimReduction {n - 1} q' i) % (2 * (n - 1)))
          (Finset.univ.filter fun i => Odd (slowANimReduction {n - 1} q' i)).card ∧
        ¬ ((∑ i, slowANimReduction {n - 1} q' i) % (2 * (n - 1)) = n - 2 ∧
          (Finset.univ.filter fun i => Odd (slowANimReduction {n - 1} q' i)).card = n) := by
  obtain ⟨S, hSmem, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨-, -, hScard, hSp⟩ := Finset.mem_filter.mp hSmem
  rw [Finset.mem_singleton] at hScard
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin] at hScard
    omega
  have hall : insert j S = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hj, hScard, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨hQs, hQo⟩ := hQ
  generalize hs : (∑ i, p i) % (2 * (n - 1)) = s
  generalize ho : (Finset.univ.filter fun i => Odd (p i)).card = o
  have hslt : s < 2 * (n - 1) := hs ▸ residue_lt hn p
  have hole : o ≤ n := ho ▸ oddCount_le p
  have key : s = 2 * (n - 1) - 1 ∧ o = 1 ∧ p j % 2 = 1 := by
    rcases slowANim_n_sub_one_option_cases hn hp hScard hSp hj hs ho rfl hQs hQo with
      ⟨-, h1, h2, h3, h4⟩ | ⟨-, -, -, -, hne, ha, h0, hk⟩
    · rcases Nat.mod_two_eq_zero_or_one (p j) with hb | hb
      · have := h4 hb
        omega
      · have := h3 hb
        rcases Nat.lt_or_ge s (n - 1) with h | h
        · have := h1 h
          omega
        · have := h2 h
          omega
    · exfalso
      by_cases hs0 : s = 0
      · have := h0 hs0
        omega
      by_cases hsk : s = n - 1
      · have := hk hsk
        omega
      obtain ⟨-, h2, h3⟩ := hne hs0 hsk
      rcases Nat.lt_or_ge s (n - 1) with h | h
      · have := h2 h
        omega
      · have := h3 (by omega)
        omega
  obtain ⟨hs1, ho1, hj1⟩ := key
  obtain ⟨e, he⟩ : ∃ e, ¬ Odd (p e) := by
    by_contra! h
    have := oddCount_eq_of_forall_odd h
    omega
  have hev : p e % 2 = 0 := by
    rw [Nat.odd_iff] at he
    omega
  have hlegal : ∀ i ∈ Finset.univ.erase e, 1 ≤ p i := by
    intro i _
    by_cases hij : i = j
    · rw [hij]
      omega
    · exact hSp i ((Finset.mem_insert.mp (hall ▸ Finset.mem_univ i)).resolve_left hij)
  have he' : e ∉ Finset.univ.erase e := Finset.notMem_erase e _
  refine ⟨slowANimAfter p (Finset.univ.erase e), erase_mem_moves hn e hlegal, ?_⟩
  generalize hs' : (∑ i, slowANimReduction {n - 1} (slowANimAfter p (Finset.univ.erase e)) i) %
    (2 * (n - 1)) = s'
  generalize ho' : (Finset.univ.filter fun i =>
    Odd (slowANimReduction {n - 1} (slowANimAfter p (Finset.univ.erase e)) i)).card = o'
  have hS' := card_univ_erase e
  rcases slowANim_n_sub_one_option_cases hn hp hS' hlegal he' hs ho rfl hs' ho' with
    ⟨-, h1, h2, h3, h4⟩ | ⟨-, -, -, hO, -⟩
  · have := h2 (by omega)
    have := h4 hev
    unfold Cond
    omega
  · have := hO (by omega)
    omega

-- Condition 3, for `n ≥ 2`: in a reduced position of Slow {n - 1}-Nim with `s = n - 2` and `o = n`,
-- every stack is odd, and playing on all stacks needs no reduction and leads to `s = 2n - 4` and
-- `o = 0`, in the pattern.
private theorem after_univ_of_q {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℕ}
    (hp : SlowANimReduced {n - 1} p) (hs : (∑ i, p i) % (2 * (n - 1)) = n - 2)
    (ho : (Finset.univ.filter fun i => Odd (p i)).card = n) :
    (∀ i, 1 ≤ p i) ∧ SlowANimReduced {n - 1} (slowANimAfter p Finset.univ) ∧
      Cond n ((∑ i, slowANimAfter p Finset.univ i) % (2 * (n - 1)))
          (Finset.univ.filter fun i => Odd (slowANimAfter p Finset.univ i)).card ∧
        ¬ ((∑ i, slowANimAfter p Finset.univ i) % (2 * (n - 1)) = n - 2 ∧
          (Finset.univ.filter fun i => Odd (slowANimAfter p Finset.univ i)).card = n) := by
  have hpos (i : Fin n) : 1 ≤ p i := by
    have := Nat.odd_iff.mp (odd_of_oddCount_eq ho i)
    omega
  have hred : SlowANimReduced {n - 1} (slowANimAfter p Finset.univ) := by
    by_contra hq
    have htot := total_of_not_reduced hn hp hpos hq
    obtain ⟨j, -, hj⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ p
    have hlow := le_sum_of_pos hpos j
    -- The residue of `(n - 1) M` is `0` or `n - 1`, by the parity of `M` (`total_residue`).
    have hr := total_residue (k := n - 1) (M := Finset.univ.sup p) (t := 0) (by omega)
    rw [Nat.add_zero, ← htot, hs] at hr
    rcases hr with ⟨-, h0⟩ | ⟨-, h1⟩
    · have hk1 : n - 1 = 1 := by omega
      rw [hk1, Nat.one_mul] at htot
      omega
    · omega
  refine ⟨hpos, hred, ?_⟩
  generalize hs' : (∑ i, slowANimAfter p Finset.univ i) % (2 * (n - 1)) = s'
  generalize ho' : (Finset.univ.filter fun i => Odd (slowANimAfter p Finset.univ i)).card = o'
  obtain ⟨h1, -, h3⟩ := after_univ_facts hn hpos hs ho hs' ho'
  have := h1 (by omega)
  unfold Cond
  omega

end slowANimAllOrAllButOne

open slowANimAllOrAllButOne

/-- **A kernel for the playable graph of Slow $\{n-1, n\}$-Nim.** Let $n \ge 2$ and
$A = \{n - 1, n\}$. For a reduced position $q$ of Slow $A$-Nim on $n$ stacks, let $s$ be the
remainder of $\sum_i q_i$ modulo $2n - 2$ and let $o$ be the number of stacks of $q$ of odd
height. The set of reduced positions $q$ with $s < n - 2$ and $o \le s$, or $s = n - 2$,
$o \equiv n \pmod 2$ and $o \ne n$, or $n - 2 < s < 2n - 3$ and $o \le 2(n - 2) - s$, is a set of
P-positions of the playable game graph of Slow $A$-Nim on $n$ stacks: no move of that graph joins
two of its elements, and every reduced position outside it has a move into it.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 8 and its proof. -/
public theorem slowANimReduced_n_sub_one_n_isPPositionSet (n : ℕ) (hn : 2 ≤ n) :
    IsPPositionSet (SlowANimReducedGraphMove {n - 1, n})
      {q : {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p} |
        let s := (∑ i, q.1 i) % (2 * n - 2)
        let o := (Finset.univ.filter fun i => Odd (q.1 i)).card
        (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2 ∧ o ≠ n) ∨
          (n - 2 < s ∧ s < 2 * n - 3 ∧ o ≤ 2 * (n - 2) - s)} := by
  have hA := subset_n_sub_one hn
  let e : {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p} →
      {p : Fin n → ℕ // SlowANimReduced {n - 1} p} :=
    fun x => ⟨x.1, (reduced_n_sub_one_n_iff hn x.1).mp x.2⟩
  have he : Function.Surjective e := fun y =>
    ⟨⟨y.1, (reduced_n_sub_one_n_iff hn y.1).mpr y.2⟩, rfl⟩
  -- The pattern of Theorem 6, the position `(n - 2, n)`, the moves on `n - 1` stacks and the
  -- moves on all stacks, each followed by the reduction.
  let P : Set {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p} :=
    {x | Cond n ((∑ i, x.1 i) % (2 * (n - 1))) (Finset.univ.filter fun i => Odd (x.1 i)).card}
  let Q : Set {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p} :=
    {x | (∑ i, x.1 i) % (2 * (n - 1)) = n - 2 ∧ (Finset.univ.filter fun i => Odd (x.1 i)).card = n}
  let M (x y : {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p}) : Prop :=
    SlowANimReducedGraphMove {n - 1} (e x) (e y)
  let E (x y : {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p}) : Prop :=
    (∀ i, 1 ≤ x.1 i) ∧ y.1 = slowANimReduction {n - 1} (slowANimAfter x.1 Finset.univ)
  have hPM : IsPPositionSet M P := (slowANimReduced_n_sub_one_isPPositionSet n hn).preimage he
  have hQP : Q ⊆ P := by
    rintro x ⟨hs, ho⟩
    change Cond n _ _
    rw [hs, ho]
    unfold Cond
    omega
  have h1 : ∀ x y, x ∈ P \ Q → y ∈ P \ Q → ¬ E x y := by
    rintro ⟨x, hx2⟩ ⟨y, hy2⟩ ⟨hxP, hxQ⟩ ⟨hyP, hyQ⟩ ⟨hpos, hyeq⟩
    have hx := (reduced_n_sub_one_n_iff hn x).mp hx2
    by_cases hq : SlowANimReduced {n - 1} (slowANimAfter x Finset.univ)
    · change y = _ at hyeq
      rw [slowANimReduction_eq_self_of_reduced hq] at hyeq
      subst hyeq
      change Cond n ((∑ i, x i) % (2 * (n - 1))) (Finset.univ.filter fun i => Odd (x i)).card
        at hxP
      change ¬ ((∑ i, x i) % (2 * (n - 1)) = n - 2 ∧
        (Finset.univ.filter fun i => Odd (x i)).card = n) at hxQ
      change Cond n ((∑ i, slowANimAfter x Finset.univ i) % (2 * (n - 1)))
        (Finset.univ.filter fun i => Odd (slowANimAfter x Finset.univ i)).card at hyP
      change ¬ ((∑ i, slowANimAfter x Finset.univ i) % (2 * (n - 1)) = n - 2 ∧
        (Finset.univ.filter fun i => Odd (slowANimAfter x Finset.univ i)).card = n) at hyQ
      have hslt := residue_lt hn x
      have hole := oddCount_le x
      generalize hs : (∑ i, x i) % (2 * (n - 1)) = s at hxP hxQ hslt
      generalize ho : (Finset.univ.filter fun i => Odd (x i)).card = o at hxP hxQ hole
      generalize hs' : (∑ i, slowANimAfter x Finset.univ i) % (2 * (n - 1)) = s' at hyP hyQ
      generalize ho' : (Finset.univ.filter fun i => Odd (slowANimAfter x Finset.univ i)).card =
        o' at hyP hyQ
      obtain ⟨f1, f2, f3⟩ := after_univ_facts hn hpos hs ho hs' ho'
      exact not_cond_of_after_univ hn hslt hole ⟨hxP, hxQ⟩ f1 f2 f3 ⟨hyP, hyQ⟩
    · obtain ⟨q', hq', hr⟩ := reduction_of_not_reduced hn hx hpos hq
      exact hPM.1 ⟨x, hx2⟩ ⟨y, hy2⟩ hxP ⟨q', hq', hyeq.trans hr⟩ hyP
  have h2 : ∀ x, x ∉ P → (∃ y ∈ Q, M x y) → ∃ y ∈ P \ Q, M x y ∨ E x y := by
    rintro ⟨x, hx2⟩ - ⟨⟨y, hy2⟩, hyQ, q, hq, hyeq⟩
    have hx := (reduced_n_sub_one_n_iff hn x).mp hx2
    change y = _ at hyeq
    subst hyeq
    obtain ⟨q', hq', hC, hnQ⟩ := exists_move_of_move_to_q hn hx hq hyQ
    exact ⟨⟨slowANimReduction {n - 1} q', (reduced_n_sub_one_n_iff hn _).mpr
      (slowANimReduced_slowANimReduction hA q')⟩, ⟨hC, hnQ⟩, Or.inl ⟨q', hq', rfl⟩⟩
  have h3 : ∀ x ∈ Q, ∃ y ∈ P \ Q, E x y := by
    rintro ⟨x, hx2⟩ ⟨hs, ho⟩
    have hx := (reduced_n_sub_one_n_iff hn x).mp hx2
    obtain ⟨hpos, hq, hC, hnQ⟩ := after_univ_of_q hn hx hs ho
    exact ⟨⟨slowANimAfter x Finset.univ, (reduced_n_sub_one_n_iff hn _).mpr hq⟩,
      ⟨hC, hnQ⟩, hpos, (slowANimReduction_eq_self_of_reduced hq).symm⟩
  have key := isPPositionSet_extend M E P Q hPM hQP h1 h2 h3
  have hrel : (fun x y => M x y ∨ E x y) = SlowANimReducedGraphMove {n - 1, n} := by
    funext x y
    apply propext
    constructor
    · rintro (⟨q, hq, h⟩ | ⟨hpos, h⟩)
      · exact ⟨q, (mem_moves_n_sub_one_n_iff (by omega)).mpr (Or.inl hq),
          h.trans (reduction_n_sub_one_n hn q).symm⟩
      · exact ⟨_, (mem_moves_n_sub_one_n_iff (by omega)).mpr (Or.inr ⟨hpos, rfl⟩),
          h.trans (reduction_n_sub_one_n hn _).symm⟩
    · rintro ⟨q, hq, h⟩
      rw [reduction_n_sub_one_n hn] at h
      rcases (mem_moves_n_sub_one_n_iff (by omega)).mp hq with hq | ⟨hpos, rfl⟩
      · exact Or.inl ⟨q, hq, h⟩
      · exact Or.inr ⟨hpos, h⟩
  have hset : P \ Q = {q : {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p} |
      let s := (∑ i, q.1 i) % (2 * n - 2)
      let o := (Finset.univ.filter fun i => Odd (q.1 i)).card
      (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2 ∧ o ≠ n) ∨
        (n - 2 < s ∧ s < 2 * n - 3 ∧ o ≤ 2 * (n - 2) - s)} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, P, Q]
    rw [show 2 * n - 2 = 2 * (n - 1) by omega]
    generalize (∑ i, x.1 i) % (2 * (n - 1)) = s
    generalize (Finset.univ.filter fun i => Odd (x.1 i)).card = o
    unfold Cond
    omega
  rw [hrel, hset] at key
  exact key

/-- **P-positions of the reduced game of Slow $\{n-1, n\}$-Nim.** Let $n \ge 2$ and
$A = \{n - 1, n\}$, and let $\tilde P$ be a set of P-positions of the playable game graph of
Slow $A$-Nim on $n$ stacks: no move of that graph joins two elements of $\tilde P$, and every
reduced position outside $\tilde P$ has a move into $\tilde P$. For a reduced position $q$, let
$s$ be the remainder of $\sum_i q_i$ modulo $2n - 2$ and let $o$ be the number of stacks of $q$
of odd height. Then $s$ and $o$ have the same parity, and $q \in \tilde P$ if and only if
$s < n - 2$ and $o \le s$, or $s = n - 2$, $o \equiv n \pmod 2$ and $o \ne n$, or
$n - 2 < s < 2n - 3$ and $o \le 2(n - 2) - s$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Theorem 8. -/
public theorem slowANimReduced_mem_pPositions_n_sub_one_n_iff (n : ℕ) (hn : 2 ≤ n)
    {P : Set {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p}}
    (hP : IsPPositionSet (SlowANimReducedGraphMove {n - 1, n}) P)
    (q : {p : Fin n → ℕ // SlowANimReduced {n - 1, n} p}) :
    let s := (∑ i, q.1 i) % (2 * n - 2)
    let o := (Finset.univ.filter fun i => Odd (q.1 i)).card
    s % 2 = o % 2 ∧
      (q ∈ P ↔ (s < n - 2 ∧ o ≤ s) ∨ (s = n - 2 ∧ o % 2 = n % 2 ∧ o ≠ n) ∨
        (n - 2 < s ∧ s < 2 * n - 3 ∧ o ≤ 2 * (n - 2) - s)) := by
  refine ⟨by rw [show 2 * n - 2 = 2 * (n - 1) by omega]; exact residue_mod_two q.1, ?_⟩
  rw [hP.eq (slowANimReducedGraphMove_wellFounded _)
    (slowANimReduced_n_sub_one_n_isPPositionSet n hn)]
  rfl

end MetaMathlibExt
