/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card

/-!
# Realising a deficiency sequence by even vertex sets

Let $f : V \to \mathbb{N}$ have even sum $s$ with $2 f(v) \le s$ for every $v$. Hakimi's theorem
(S. L. Hakimi, *On the degrees of the vertices of a directed graph*, J. Franklin Inst. 279
(1965), 290–308 (not read; unverified)) says that $f$ is the degree sequence of a loopless
multigraph: there are $s/2$ pairs $(a_i, b_i)$ of distinct vertices such that every $v$ lies in
exactly $f(v)$ of them. A greedy colouring then splits the pairs into few classes of vertex-disjoint
pairs, each of bounded size. The unions of the classes are vertex sets of even size, and every
vertex $v$ lies in exactly $f(v)$ of them. This is the deficiency step of the proof of Theorem 1.6
of S. Glock, D. Kühn and D. Osthus, *Optimal path and cycle decompositions of dense quasirandom
graphs*, J. Combin. Theory Ser. B 118 (2016), where $f$ is the deficiency
$\Delta(G) - d_G(v)$ of a graph $G$.

## Main definitions

* `pairCount a b h v`: the number of indices $i < h$ with $v \in \{a_i, b_i\}$.
* `pairUnion a b col h j`: the union of the pairs $\{a_i, b_i\}$, $i < h$, of colour $j$.

## Main results

* `exists_pairs_of_even_sum`: Hakimi's theorem.
* `exists_sets_of_even_sum`: even sets realising a deficiency sequence.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

variable {V : Type*} [DecidableEq V]

-- **Number of pairs at a vertex.** For sequences $(a_i)_{i \in \mathbb{N}}$ and
-- $(b_i)_{i \in \mathbb{N}}$ of elements of a set $V$, a number $h \in \mathbb{N}$ and $v \in V$,
-- the number of indices $i < h$ with $a_i = v$ or $b_i = v$, that is, the number of the pairs
-- $(a_i, b_i)$, $i < h$, that contain $v$.
def pairCount (a b : ℕ → V) (h : ℕ) (v : V) : ℕ :=
  ((range h).filter fun i => a i = v ∨ b i = v).card

-- **Union of a colour class of pairs.**
-- $\bigcup \{\{a_i, b_i\} : i < h,\ \mathrm{col}(i) = j\}$.
def pairUnion (a b : ℕ → V) (col : ℕ → ℕ) (h j : ℕ) : Finset V :=
  ((range h).filter fun i => col i = j).biUnion fun i => {a i, b i}

/-- **Hakimi's theorem.** Let $V$ be a finite nonempty set and $f : V \to \mathbb{N}$ a function
with $\sum_{u \in V} f(u)$ even and $2 f(v) \le \sum_{u \in V} f(u)$ for every $v \in V$. Then
there are $h \in \mathbb{N}$ with $2h = \sum_{u \in V} f(u)$ and pairs $(a_i, b_i)$, $i < h$,
of elements of $V$ with $a_i \ne b_i$, such that every $v \in V$ lies in exactly $f(v)$ of the
pairs: $f(v)$ is the number of $i < h$ with $a_i = v$ or $b_i = v$. In other words, $f$ is the
degree sequence of a loopless multigraph on $V$ with $h$ edges.

The proof is derived here. Glock, Kühn and Osthus state the result as their Theorem 7.1 and
attribute it to S. L. Hakimi.

Source: [S. Glock, D. Kühn and D. Osthus, *Optimal path and cycle decompositions of dense
quasirandom graphs* (Theorem 7.1)][glock2016optimal]. -/
theorem exists_pairs_of_even_sum [Fintype V] [Nonempty V] (f : V → ℕ)
    (heven : Even (∑ v, f v)) (hmax : ∀ v, 2 * f v ≤ ∑ v, f v) :
    ∃ (h : ℕ) (a b : ℕ → V), 2 * h = ∑ v, f v ∧ (∀ i < h, a i ≠ b i) ∧
      ∀ v, pairCount a b h v = f v := by
  suffices H : ∀ s, ∀ f : V → ℕ, ∑ v, f v = s → Even s → (∀ v, 2 * f v ≤ s) →
      ∃ (h : ℕ) (a b : ℕ → V), 2 * h = s ∧ (∀ i < h, a i ≠ b i) ∧
        ∀ v, pairCount a b h v = f v from H _ f rfl heven hmax
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro f hs hev hmx
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · refine ⟨0, fun _ => Classical.arbitrary V, fun _ => Classical.arbitrary V, rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun v => ?_⟩
    have := (sum_eq_zero_iff.1 hs) v (mem_univ v)
    simp [pairCount, this]
  obtain ⟨u, -, hu⟩ := exists_max_image univ f ⟨Classical.arbitrary V, mem_univ _⟩
  have hsplit : f u + ∑ v ∈ univ.erase u, f v = s := by
    rw [add_sum_erase _ _ (mem_univ u)]
    exact hs
  have hne : (univ.erase u).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [h0, sum_empty] at hsplit
    have := hmx u
    omega
  obtain ⟨u', hu'mem, hu'⟩ := exists_max_image (univ.erase u) f hne
  have hu'u : u' ≠ u := ne_of_mem_erase hu'mem
  have hfu' : 0 < f u' := by
    by_contra h0
    push Not at h0
    have : ∑ v ∈ univ.erase u, f v = 0 := sum_eq_zero fun v hv => by
      have := hu' v hv
      omega
    have := hmx u
    omega
  have hfuu' : f u' ≤ f u := hu u' (mem_univ _)
  set g : V → ℕ := fun v => if v = u ∨ v = u' then 1 else 0 with hg
  set f' : V → ℕ := fun v => f v - g v with hf'
  have hfg : ∀ v, f v = f' v + g v := by
    intro v
    simp only [hf', hg]
    split_ifs with hv
    · rcases hv with rfl | rfl <;> omega
    · omega
  have hgsum : ∑ v, g v = 2 := by
    have : (univ.filter fun v => v = u ∨ v = u') = {u, u'} := by
      ext v
      simp
    rw [hg, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one, this,
      card_pair hu'u.symm]
  have hsum' : ∑ v, f' v = s - 2 := by
    have : ∑ v, f v = ∑ v, f' v + ∑ v, g v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => hfg v
    omega
  have hs2 : 2 ≤ s := by
    have : ∑ v, g v ≤ ∑ v, f v := sum_le_sum fun v _ => by
      have := hfg v
      omega
    omega
  have hev' : Even (s - 2) := by
    obtain ⟨m, hm⟩ := hev
    exact ⟨m - 1, by omega⟩
  have hmx' : ∀ v, 2 * f' v ≤ s - 2 := by
    intro v
    have h1 := hfg v
    have h2 := hmx v
    by_cases hv : v = u ∨ v = u'
    · have : g v = 1 := by simp [hg, hv]
      omega
    · have hgv : g v = 0 := by simp [hg, hv]
      push Not at hv
      have hv1 : f v ≤ f u' := hu' v (mem_erase.2 ⟨hv.1, mem_univ _⟩)
      have h3 : f u + f u' + f v ≤ s := by
        have hsub : ({u, u', v} : Finset V) ⊆ univ := subset_univ _
        have := sum_le_sum_of_subset (f := f) hsub
        rw [hs, sum_insert (by simp [hu'u.symm, hv.1.symm]),
          sum_insert (by simp [hv.2.symm]), sum_singleton] at this
        omega
      obtain ⟨m, hm⟩ := hev
      omega
  obtain ⟨h, a, b, hh, hab, hcnt⟩ := ih (s - 2) (by omega) f' hsum' hev' hmx'
  refine ⟨h + 1, fun i => if i = h then u else a i, fun i => if i = h then u' else b i,
    by omega, fun i hi => ?_, fun v => ?_⟩
  · by_cases hih : i = h
    · simp only [hih, ↓reduceIte]
      exact hu'u.symm
    · simp only [hih, ↓reduceIte]
      exact hab i (by omega)
  · have hcongr : ((range h).filter fun i => (if i = h then u else a i) = v ∨
        (if i = h then u' else b i) = v) = (range h).filter fun i => a i = v ∨ b i = v :=
      filter_congr fun i hi => by
        have : i ≠ h := (mem_range.1 hi).ne
        simp [this]
    rw [pairCount, range_add_one, filter_insert]
    simp only [↓reduceIte]
    have h1 := hfg v
    have h2 := hcnt v
    rw [pairCount] at h2
    split_ifs with hv
    · rw [card_insert_of_notMem (by simp), hcongr, h2]
      have : g v = 1 := by
        simp only [hg, hv.imp Eq.symm Eq.symm, ↓reduceIte]
      omega
    · rw [hcongr, h2]
      have : g v = 0 := by
        have hv' : ¬(v = u ∨ v = u') := fun h' => hv (h'.imp Eq.symm Eq.symm)
        simp only [hg, hv', ↓reduceIte]
      omega

-- **Greedy colouring of pairs.** Let $(a_i, b_i)$, $i < h$, be pairs such that every vertex
-- lies in at most $M$ of them, and let $K \ge 2M$ and $C$ satisfy $h \le (K + 2 - 2M) C$. Then
-- there is a colouring $\mathrm{col}$ of the pairs with colours $< K$ such that pairs of the same
-- colour are vertex-disjoint and every colour is used on at most $C$ pairs.
private theorem exists_greedy_coloring_of_pairs (h M C K : ℕ) (a b : ℕ → V)
    (hcnt : ∀ v, pairCount a b h v ≤ M) (hK : h ≤ (K + 2 - 2 * M) * C) (hMK : 2 * M ≤ K) :
    ∃ col : ℕ → ℕ, (∀ i < h, col i < K) ∧
      (∀ i < h, ∀ i' < h, i ≠ i' → col i = col i' →
        a i ≠ a i' ∧ a i ≠ b i' ∧ b i ≠ a i' ∧ b i ≠ b i') ∧
      ∀ j, ((range h).filter fun i => col i = j).card ≤ C := by
  suffices H : ∀ m ≤ h, ∃ col : ℕ → ℕ, (∀ i < m, col i < K) ∧
      (∀ i < m, ∀ i' < m, i ≠ i' → col i = col i' →
        a i ≠ a i' ∧ a i ≠ b i' ∧ b i ≠ a i' ∧ b i ≠ b i') ∧
      ∀ j, ((range m).filter fun i => col i = j).card ≤ C from H h le_rfl
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ m ihm =>
  intro hm
  obtain ⟨col, h1, h2, h3⟩ := ihm (by omega)
  have hmh : m < h := by omega
  set conf := (range m).filter fun i => a i = a m ∨ a i = b m ∨ b i = a m ∨ b i = b m
    with hconf_def
  set bad1 := conf.image col with hbad1_def
  set bad2 := (range K).filter fun j => ((range m).filter fun i => col i = j).card = C
    with hbad2_def
  have hconf : conf.card + 2 ≤ 2 * M := by
    set PA := (range h).filter fun i => a i = a m ∨ b i = a m
    set PB := (range h).filter fun i => a i = b m ∨ b i = b m
    have hsub : conf ⊆ PA.erase m ∪ PB.erase m := by
      intro i hi
      rw [hconf_def, mem_filter, mem_range] at hi
      obtain ⟨him, hc⟩ := hi
      have hne : i ≠ m := him.ne
      have hih : i < h := by omega
      rw [mem_union, mem_erase, mem_erase, mem_filter, mem_filter, mem_range]
      rcases hc with hc | hc | hc | hc
      · exact Or.inl ⟨hne, hih, Or.inl hc⟩
      · exact Or.inr ⟨hne, hih, Or.inl hc⟩
      · exact Or.inl ⟨hne, hih, Or.inr hc⟩
      · exact Or.inr ⟨hne, hih, Or.inr hc⟩
    have hA : m ∈ PA := by simp [PA, hmh]
    have hB : m ∈ PB := by simp [PB, hmh]
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem hA, card_erase_of_mem hB] at hc1
    have ha : PA.card ≤ M := hcnt (a m)
    have hb : PB.card ≤ M := hcnt (b m)
    have hA1 := card_pos.2 ⟨m, hA⟩
    have hB1 := card_pos.2 ⟨m, hB⟩
    omega
  have hbad1 : bad1.card + 2 ≤ 2 * M := by
    have : bad1.card ≤ conf.card := card_image_le
    omega
  have hpd : (bad2 : Set ℕ).PairwiseDisjoint fun j => (range m).filter fun i => col i = j := by
    intro j _ j' _ hjj'
    change Disjoint ((range m).filter fun i => col i = j) ((range m).filter fun i => col i = j')
    rw [disjoint_left]
    intro i hi hi'
    exact hjj' ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)
  have hsum : bad2.card * C ≤ m := by
    calc bad2.card * C = ∑ _j ∈ bad2, C := by rw [sum_const, smul_eq_mul]
      _ = ∑ j ∈ bad2, ((range m).filter fun i => col i = j).card :=
          sum_congr rfl fun j hj => ((mem_filter.1 hj).2).symm
      _ = (bad2.biUnion fun j => (range m).filter fun i => col i = j).card :=
          (card_biUnion hpd).symm
      _ ≤ m := (card_le_card (biUnion_subset.2 fun j _ => filter_subset _ _)).trans
          (card_range m).le
  have hbad2 : bad2.card + 2 * M ≤ K + 1 := by
    have hlt : bad2.card * C < (K + 2 - 2 * M) * C := lt_of_le_of_lt hsum (by omega)
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hcard : (bad1 ∪ bad2).card < K := (card_union_le _ _).trans_lt (by omega)
  obtain ⟨c, hc⟩ : ((range K) \ (bad1 ∪ bad2)).Nonempty := by
    rw [← card_pos]
    have := card_le_card_sdiff_add_card (s := range K) (t := bad1 ∪ bad2)
    rw [card_range] at this
    omega
  rw [mem_sdiff, mem_range, mem_union, not_or] at hc
  obtain ⟨hcK, hc1, hc2⟩ := hc
  have hconf_mem : ∀ i < m, (a i = a m ∨ a i = b m ∨ b i = a m ∨ b i = b m) → col i ≠ c := by
    intro i hi hci hcol
    exact hc1 (mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, hci⟩, hcol⟩)
  refine ⟨fun i => if i = m then c else col i, fun i hi => ?_, fun i hi i' hi' hii' hcol => ?_,
    fun j => ?_⟩
  · by_cases him : i = m
    · simp only [him, ↓reduceIte]
      exact hcK
    · simp only [him, ↓reduceIte]
      exact h1 i (by omega)
  · by_cases him : i = m <;> by_cases hi'm : i' = m
    · exact absurd (him.trans hi'm.symm) hii'
    · subst him
      simp only [hi'm, ↓reduceIte] at hcol
      have hi'lt : i' < i := by omega
      have := hconf_mem i' hi'lt
      refine ⟨fun h' => this (Or.inl h'.symm) hcol.symm,
        fun h' => this (Or.inr (Or.inr (Or.inl h'.symm))) hcol.symm,
        fun h' => this (Or.inr (Or.inl h'.symm)) hcol.symm,
        fun h' => this (Or.inr (Or.inr (Or.inr h'.symm))) hcol.symm⟩
    · subst hi'm
      simp only [him, ↓reduceIte] at hcol
      have hilt : i < i' := by omega
      have := hconf_mem i hilt
      exact ⟨fun h' => this (Or.inl h') hcol, fun h' => this (Or.inr (Or.inl h')) hcol,
        fun h' => this (Or.inr (Or.inr (Or.inl h'))) hcol,
        fun h' => this (Or.inr (Or.inr (Or.inr h'))) hcol⟩
    · simp only [him, hi'm, ↓reduceIte] at hcol
      exact h2 i (by omega) i' (by omega) hii' hcol
  · have hcongr : ((range m).filter fun i => (if i = m then c else col i) = j) =
        (range m).filter fun i => col i = j :=
      filter_congr fun i hi => by simp only [(mem_range.1 hi).ne, ↓reduceIte]
    rw [range_add_one, filter_insert]
    split_ifs with hj
    · rw [card_insert_of_notMem (by simp), hcongr]
      have hjc : c = j := by simpa using hj
      subst hjc
      have := h3 c
      have hne : ((range m).filter fun i => col i = c).card ≠ C := fun heq =>
        hc2 (mem_filter.2 ⟨mem_range.2 hcK, heq⟩)
      omega
    · rw [hcongr]
      exact h3 j

-- **Size of a colour class.** If $a_i \ne b_i$ and pairs of the same colour are
-- vertex-disjoint, the union of the pairs of colour $j$ has exactly twice as many vertices as
-- there are pairs of colour $j$.
private theorem card_pairUnion {a b : ℕ → V} {col : ℕ → ℕ} {h : ℕ} (hab : ∀ i < h, a i ≠ b i)
    (hdisj : ∀ i < h, ∀ i' < h, i ≠ i' → col i = col i' →
      a i ≠ a i' ∧ a i ≠ b i' ∧ b i ≠ a i' ∧ b i ≠ b i') (j : ℕ) :
    (pairUnion a b col h j).card = 2 * ((range h).filter fun i => col i = j).card := by
  have hpd : (((range h).filter fun i => col i = j : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun i => ({a i, b i} : Finset V) := by
    intro i hi i' hi' hii'
    rw [mem_coe, mem_filter, mem_range] at hi hi'
    obtain ⟨h1, h2, h3, h4⟩ := hdisj i hi.1 i' hi'.1 hii' (hi.2.trans hi'.2.symm)
    change Disjoint ({a i, b i} : Finset V) {a i', b i'}
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_insert, mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h' | h'
    · exact h1 h'
    · exact h2 h'
    · exact h3 h'
    · exact h4 h'
  rw [pairUnion, card_biUnion hpd, sum_congr rfl fun i hi =>
    card_pair (hab i (mem_range.1 (mem_filter.1 hi).1)), sum_const, smul_eq_mul, mul_comm]

-- **Multiplicity of a vertex.** If all colours are below $K \le k$ and pairs of the same
-- colour are vertex-disjoint, then $v$ lies in the unions of exactly as many colours $j < k$ as
-- there are pairs containing $v$.
private theorem card_filter_mem_pairUnion {a b : ℕ → V} {col : ℕ → ℕ} {h K k : ℕ}
    (hK : ∀ i < h, col i < K) (hKk : K ≤ k)
    (hdisj : ∀ i < h, ∀ i' < h, i ≠ i' → col i = col i' →
      a i ≠ a i' ∧ a i ≠ b i' ∧ b i ≠ a i' ∧ b i ≠ b i') (v : V) :
    ((range k).filter fun j => v ∈ pairUnion a b col h j).card = pairCount a b h v := by
  symm
  refine card_bij (fun i _ => col i) (fun i hi => ?_) (fun i hi i' hi' heq => ?_)
    (fun j hj => ?_)
  · rw [mem_filter, mem_range] at hi ⊢
    refine ⟨(hK i hi.1).trans_le hKk, ?_⟩
    rw [pairUnion, mem_biUnion]
    refine ⟨i, mem_filter.2 ⟨mem_range.2 hi.1, rfl⟩, ?_⟩
    rcases hi.2 with h' | h' <;> simp [h']
  · by_contra hne
    rw [mem_filter, mem_range] at hi hi'
    obtain ⟨h1, h2, h3, h4⟩ := hdisj i hi.1 i' hi'.1 hne heq
    rcases hi.2 with h' | h' <;> rcases hi'.2 with h'' | h''
    · exact h1 (h'.trans h''.symm)
    · exact h2 (h'.trans h''.symm)
    · exact h3 (h'.trans h''.symm)
    · exact h4 (h'.trans h''.symm)
  · rw [mem_filter, pairUnion, mem_biUnion] at hj
    obtain ⟨-, i, hi, hv⟩ := hj
    rw [mem_filter, mem_range] at hi
    refine ⟨i, ?_, hi.2⟩
    rw [mem_filter, mem_range]
    refine ⟨hi.1, ?_⟩
    rw [mem_insert, mem_singleton] at hv
    rcases hv with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm

-- **Even sets realising a deficiency sequence.** Let $V$ be a finite nonempty set, let
-- $M, C \in \mathbb{N}$ with $C > 0$, and let $f : V \to \mathbb{N}$ be a function with
-- $\sum_{u \in V} f(u)$ even and, for every $v \in V$, $f(v) \le M$ and
-- $2 f(v) \le \sum_{u \in V} f(u)$. Then there are $k \in \mathbb{N}$ with $k \ge 1$ and
-- $2Ck \le 2C(2M + 1) + \sum_{u \in V} f(u)$, and subsets $U_j \subseteq V$ for $j \in \mathbb{N}$,
-- each of even size at most $2C$, such that every $v \in V$ lies in exactly $f(v)$ of the sets
-- $U_0, \dots, U_{k-1}$.
theorem exists_sets_of_even_sum [Fintype V] [Nonempty V] (f : V → ℕ) (M C : ℕ) (hC : 0 < C)
    (hfM : ∀ v, f v ≤ M) (heven : Even (∑ v, f v)) (hmax : ∀ v, 2 * f v ≤ ∑ v, f v) :
    ∃ (k : ℕ) (U : ℕ → Finset V), 1 ≤ k ∧ k * (2 * C) ≤ (2 * M + 1) * (2 * C) + ∑ v, f v ∧
      (∀ j, Even (U j).card) ∧ (∀ j, (U j).card ≤ 2 * C) ∧
      ∀ v, ((range k).filter fun j => v ∈ U j).card = f v := by
  obtain ⟨h, a, b, hh, hab, hcnt⟩ := exists_pairs_of_even_sum f heven hmax
  obtain ⟨q, hq⟩ : ∃ q, q = h / C := ⟨_, rfl⟩
  have hqC : q * C ≤ h := by
    rw [hq]
    exact Nat.div_mul_le_self h C
  have h1 : h < q * C + C := by
    rw [hq]
    exact Nat.lt_div_mul_add hC
  obtain ⟨col, hcolK, hcoldisj, hcolC⟩ := exists_greedy_coloring_of_pairs h M C (2 * M + q) a b
    (fun v => (hcnt v).le.trans (hfM v)) (by
      have e1 : 2 * M + q + 2 - 2 * M = q + 2 := by omega
      have e2 : (q + 2) * C = q * C + 2 * C := by ring
      rw [e1, e2]
      omega) (by omega)
  refine ⟨2 * M + q + 1, fun j => pairUnion a b col h j, by omega, ?_, fun j => ?_, fun j => ?_,
    fun v => ?_⟩
  · have e3 : (2 * M + q + 1) * (2 * C) = (2 * M + 1) * (2 * C) + 2 * (q * C) := by ring
    rw [e3]
    omega
  · rw [card_pairUnion hab hcoldisj j]
    exact even_two_mul _
  · rw [card_pairUnion hab hcoldisj j]
    have := hcolC j
    omega
  · exact (card_filter_mem_pairUnion hcolK (by omega) hcoldisj v).trans (hcnt v)

end MathlibExt.Combinatorics.LinearHypergraph
