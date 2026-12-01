/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.GameTheory.SlowANim
import MathlibExt.GameTheory.SlowANimGeneralReduction
import MathlibExt.GameTheory.SlowANimReducedMin

/-!
# The maximal reduced cap in Slow A-Nim

A play on a reduced truncation lifts to the original position. Conversely, a play that
removes `h` tokens from one stack forces the truncation at `h` to satisfy the reducedness
criterion. The terminal positions used to minimize different stack heights may differ.
For $A \subseteq \{1, \dots, n\}$, reduction also preserves each finite legal sequence
of moves on the labelled stacks, not just the existence of a play of a given length.

## References

* Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow A-Nim*, INTEGERS 26 (2026), Article G3, pp. 1–25, Definition 2 and Lemmas 1–3.
  Lemma 1 (p. 8) compares stack usage with the minimum reachable terminal height.
-/

namespace MetaMathlibExt

private abbrev Play {n : ℕ} (A : Finset ℕ) :=
  Relation.ReflTransGen (fun x y : Fin n → ℕ => y ∈ slowANimMoves A x)

-- Minimize total height over descendants, not the height of a distinguished stack.
private theorem terminal_descendant {n : ℕ} (A : Finset ℕ) (p : Fin n → ℕ) :
    ∃ t, Play A p t ∧ slowANimMoves A t = ∅ := by
  let totals : Set ℕ := (fun q : Fin n → ℕ => ∑ i, q i) '' {q | Play A p q}
  have hn : totals.Nonempty := ⟨_, p, Relation.ReflTransGen.refl, rfl⟩
  obtain ⟨t, ht, heq⟩ := Nat.sInf_mem hn
  refine ⟨t, ht, Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_⟩
  have hlo := Nat.sInf_le (s := totals) (show (∑ i, u i) ∈ totals from ⟨u, ht.tail hu, rfl⟩)
  have hlt := sum_lt_of_mem_slowANimMoves A t u hu
  change (∑ i, t i) = sInf totals at heq
  exact hlt.not_ge (heq ▸ hlo)

-- Count moves and tokens together: each label loses at most one token per move,
-- while the whole board loses at least `a`.
private theorem play_budget {n : ℕ} {A : Finset ℕ} {p q : Fin n → ℕ}
    (h : Play A p q) (a : ℕ) (ha : ∀ c ∈ A, a ≤ c) :
    ∃ k : ℕ, (∀ i, q i ≤ p i ∧ p i ≤ q i + k) ∧ (∑ i, q i) + a * k ≤ ∑ i, p i := by
  induction h with
  | refl => exact ⟨0, by simp, by simp⟩
  | @tail q r _ step ih =>
    obtain ⟨k, hk, hsum⟩ := ih
    simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter] at step
    obtain ⟨S, ⟨_, _, hcard, hpos⟩, rfl⟩ := step
    refine ⟨k + 1, fun i => ?_, ?_⟩
    · obtain ⟨hlo, hhi⟩ := hk i
      unfold slowANimAfter
      split_ifs <;> omega
    · have := sum_slowANimAfter_add_card q S hpos
      have := ha _ hcard
      rw [Nat.mul_succ]
      omega

-- The same labeled stack sets still give legal moves after adding a fixed reserve.
private theorem play_add_reserve {n : ℕ} {A : Finset ℕ} {p q : Fin n → ℕ}
    (h : Play A p q) (d : Fin n → ℕ) : Play A (p + d) (q + d) := by
  apply Relation.ReflTransGen.lift (fun x : Fin n → ℕ => x + d) _ _ _ h
  intro x y hxy
  simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter] at hxy ⊢
  obtain ⟨S, ⟨hu, hn, hc, hp⟩, rfl⟩ := hxy
  refine ⟨S, ⟨hu, hn, hc, fun i hi => (hp i hi).trans (Nat.le_add_right ..)⟩, ?_⟩
  funext i
  simp only [slowANimAfter, Pi.add_apply]
  split_ifs with hi
  · have := hp i hi
    omega
  · rfl

-- An emptying play for `q i` removes at least that many tokens from `p i`:
-- extend the lifted play to a terminal one before taking the infimum.
private theorem reduced_le_reduction {n : ℕ} {A : Finset ℕ} {p q : Fin n → ℕ}
    (hq : SlowANimReduced A q) (hle : q ≤ p) (i : Fin n) : q i ≤ slowANimReduction A p i := by
  obtain ⟨t, ht, _, hi⟩ := hq i
  let d := p - q
  have start : q + d = p := funext fun j => Nat.add_sub_of_le (hle j)
  have lifted := play_add_reserve ht d
  rw [start] at lifted
  obtain ⟨u, hu, hterminal⟩ := terminal_descendant A (t + d)
  obtain ⟨_, bounds, _⟩ := play_budget hu 0 (fun _ _ => Nat.zero_le _)
  have hui : u i ≤ p i - q i := by simpa [d, hi] using (bounds i).1
  unfold slowANimReduction
  have h := Nat.sInf_le (s := (fun v : Fin n → ℕ => v i) '' {v | Play A p v ∧
    slowANimMoves A v = ∅}) (show u i ∈ _ from ⟨u, ⟨lifted.trans hu, hterminal⟩, rfl⟩)
  simp only [Play] at h
  have hqi : q i ≤ p i := hle i
  omega

-- A play of length `k` spends at least `min A * k` tokens, with at most
-- `min (p j) k` available from stack `j`. Thus the cap at `k` is reduced.
-- Truncating further to the actual loss at a particular stack preserves reducedness.
private theorem reduced_cap_of_play {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    {p q : Fin n → ℕ} (h : Play A p q) (i : Fin n) :
    SlowANimReduced A fun j => min (p j) (p i - q i) := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · have heq : q = p := (Relation.reflTransGen_iff_eq (r := fun x y => y ∈ slowANimMoves ∅ x)
        (fun _ => by simp [slowANimMoves])).mp h
    simpa [heq] using (slowANimReduced_zero (n := n) ∅)
  let a := A.min' hn
  obtain ⟨k, hk, hsum⟩ := play_budget h a (fun c hc => Finset.min'_le A c hc)
  have avail : (∑ j, p j) ≤ (∑ j, q j) + ∑ j, min (p j) k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by have := (hk j).2; omega
  have hcap : SlowANimReduced A (fun j => min (p j) k) := by
    apply (slowANimReduced_iff_nirb n A hA hn _).2
    have hsup : (Finset.univ.sup fun j => min (p j) k) ≤ k :=
      Finset.sup_le fun j _ => min_le_right (p j) k
    exact (Nat.mul_le_mul_left a hsup).trans (by omega)
  have hki : p i - q i ≤ k := Nat.sub_le_iff_le_add'.mpr (hk i).2
  simpa only [min_assoc, min_eq_right hki] using
    slowANimReduced_min n A hA _ hcap (p i - q i)

/-- **The reduction chops at the largest reduced height.** Let $A \subseteq \{1, \dots, n\}$ and
let $p$ be a position of Slow$A$-Nim on $n$ stacks, with largest stack height $M = \max_i p_i$
($M = 0$ when $n = 0$). For $m \in \mathbb{N}$ write $\mathrm{ctt}(p, m)$ for the position whose
stack $i$ has height $\min(p_i, m)$. If $m \le M$, the position $\mathrm{ctt}(p, m)$ is reduced,
and $\mathrm{ctt}(p, m')$ is not reduced for any $m'$ with $m < m' \le M$, then the reduction of
$p$ is $r(p) = \mathrm{ctt}(p, m)$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Lemma 3. -/
public theorem slowANimReduction_eq_min (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n)
    (p : Fin n → ℕ) (m : ℕ) (hm : m ≤ Finset.univ.sup p)
    (hred : SlowANimReduced A fun i => min (p i) m)
    (hmax : ∀ m', m < m' → m' ≤ Finset.univ.sup p → ¬ SlowANimReduced A fun i => min (p i) m') :
    slowANimReduction A p = fun i => min (p i) m := by
  funext i
  apply le_antisymm _ (reduced_le_reduction hred (fun j => min_le_left (p j) m) i)
  have hpi := slowANimReduction_le A p i
  have hM : p i ≤ Finset.univ.sup p := Finset.le_sup (Finset.mem_univ i)
  refine le_min hpi ?_
  rcases hm.lt_or_eq with _ | rfl
  · let heights : Set ℕ := (fun t : Fin n → ℕ => t i) '' {t | Play A p t ∧ slowANimMoves A t = ∅}
    obtain ⟨u, hu⟩ := terminal_descendant A p
    have hn : heights.Nonempty := ⟨_, u, hu, rfl⟩
    obtain ⟨t, ⟨ht, _⟩, heq⟩ := Nat.sInf_mem hn
    change t i = sInf heights at heq
    change p i - sInf heights ≤ m
    rw [← heq]
    exact le_of_not_gt fun hgt => hmax _ hgt ((Nat.sub_le ..).trans hM)
      (reduced_cap_of_play hA ht i)
  · exact hpi.trans hM

-- Reading a legal list as a play accounts for every token spent on each stack.
private theorem play_of_legalSeq {n : ℕ} {A : Finset ℕ} {p : Fin n → ℕ}
    {ss : List (Finset (Fin n))} (h : SlowANimLegalSeq A p ss) :
    ∃ q, Play A p q ∧ ∀ i : Fin n, q i + ss.countP (fun S => decide (i ∈ S)) = p i := by
  induction ss generalizing p with
  | nil => exact ⟨p, .refl, by simp⟩
  | cons S ss ih =>
    rw [SlowANimLegalSeq] at h
    obtain ⟨hne, hcard, hpos, htail⟩ := h
    have step : slowANimAfter p S ∈ slowANimMoves A p := by
      simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter]
      exact ⟨S, ⟨Finset.mem_univ _, hne, hcard, hpos⟩, rfl⟩
    obtain ⟨q, hq, hcount⟩ := ih htail
    refine ⟨q, hq.head step, fun i => ?_⟩
    have hi' := hcount i
    by_cases hi : i ∈ S
    · have hp := hpos i hi
      simp [slowANimAfter, hi] at hi'
      simp [hi]
      omega
    · simpa [slowANimAfter, hi] using hi'

/-- **Legal move sequences depend only on the reduction.** Let $A \subseteq \{1, \dots, n\}$ and
let $p$ be a position of Slow$A$-Nim on $n$ stacks, with reduction $r(p)$. A finite sequence of
moves, each given by its set of stacks, is legal from $r(p)$ if and only if it is legal from $p$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Lemma 1. -/
public theorem slowANimLegalSeq_reduction_iff (n : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 n) (p : Fin n → ℕ) (ss : List (Finset (Fin n))) :
    SlowANimLegalSeq A (slowANimReduction A p) ss ↔ SlowANimLegalSeq A p ss := by
  have hAz : 0 ∉ A := fun h => (by decide : ¬ 1 ≤ (0 : ℕ)) (Finset.mem_Icc.mp (hA h)).1
  constructor
  · intro h
    obtain ⟨hsizes, hcount⟩ := (slowANimLegalSeq_iff_countP_le hAz _ _).mp h
    exact (slowANimLegalSeq_iff_countP_le hAz _ _).mpr
      ⟨hsizes, fun i => (hcount i).trans (slowANimReduction_le A p i)⟩
  · intro h
    refine (slowANimLegalSeq_iff_countP_le hAz _ _).mpr
      ⟨((slowANimLegalSeq_iff_countP_le hAz _ _).mp h).1, fun i => ?_⟩
    obtain ⟨q, hq, hcount⟩ := play_of_legalSeq h
    obtain ⟨t, ht, hterminal⟩ := terminal_descendant A q
    obtain ⟨_, hbounds, _⟩ := play_budget ht 0 (fun _ _ => Nat.zero_le _)
    have hmin := Nat.sInf_le (s := (fun u : Fin n → ℕ => u i) '' {u | Play A p u ∧
      slowANimMoves A u = ∅}) (show t i ∈ _ from ⟨t, ⟨hq.trans ht, hterminal⟩, rfl⟩)
    have hlo := hmin.trans (hbounds i).1
    have hspent := hcount i
    unfold slowANimReduction
    simp only [Play] at hlo
    omega

end MetaMathlibExt
