/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise


/-!
# Unsafe unitigs under incomplete coverage

Rahman and Medvedev characterize when a unitig of the de Bruijn graph built from error-free reads
is not spelled by the sequenced part of the genome. Words are lists over an alphabet with decidable
equality, `kmers k S` lists the length-`k` windows of `S` (`DeBruijn.kmers`), `spell` glues a
walk of `k`-mers along its `(k-1)`-overlaps (`DeBruijn.spell`), and `x <:+: y` says that `x` is a
contiguous substring of `y`. `pre_k(S)` and `suf_k(S)` are `S.take k` and
`S.drop (S.length - k)`.

* The basic de Bruijn graph `G_basic(K)` of a finite set `K` of `k`-mers is
  `CompactedDeBruijn.deBruijnAdj K`, with degrees `CompactedDeBruijn.inDeg` and
  `CompactedDeBruijn.outDeg`. `kmerSet k 𝒮` is the `k`-mer set `sp_k(𝒮)` of a finite set of
  strings, and `occ y x` counts the occurrences of `x` in `y`.
* `IsUnitig K w` is the source's unitig: a walk `w = (x₀, …, x_m)` that is not a periodic cycle
  (`IsPeriodicCycle`), with `d⁻(xᵢ) = 1` for `1 ≤ i ≤ m` and `d⁺(xᵢ) = 1` for `0 ≤ i < m`.
  `IsMaximalUnitig K w` says that `w` is not a proper subwalk of another unitig.
* Reads are intervals `[a, b)` of positions of a genome `X`. `IsCoveredInterval` holds for the
  intervals spanned by a chain of reads in which consecutive reads overlap in at least `k - 1`
  positions (`ReadLink`), `IsSequencedInterval` for the maximal ones, and
  `sequencedSegments X R k` is the set of their strings (`window`), the sequenced segments.
* `IsUnsafe 𝒮 w` says that `spell w` is a substring of no `S ∈ 𝒮`, and `UnsafeCase k w S` is the
  disjunction of the four cases of the characterization for one string `S`.

## Main results

* `isUnsafe_iff` (Theorem 1): for `1 ≤ k`, a unitig `w` of `G_basic(sp_k(𝒮))` is unsafe iff every
  `S ∈ 𝒮` satisfies one of the four cases; `not_infix_iff_unsafeCase` is the form for one string
  `S`, whose `k`-mers lie in the vertex set; `isUnsafe_sequencedSegments_iff` applies Theorem 1 to
  the sequenced segments of error-free reads inside the genome, whose `k`-mers are those of the
  reads (`kmerSet_sequencedSegments`).
* `not_infix_iff_perfectCoverage` (Corollary 1): for one string `X`, `spell w` is not a substring of
  `X` iff `pre_k(X) = xᵢ` and `suf_k(X) = x_{i-1}` each occur once in `X`, or both occur twice with
  `pre_k(X) = xᵢ`, `suf_k(X) = xⱼ` and `0 < i ≤ j < m`.
* `eq_of_isMaximalUnitig_of_not_infix` (derived): if `G_basic(sp_k(X))` has no circular unitig, two
  maximal unitigs whose spellings are not substrings of `X` are equal.
* `kmers_getElem?_add`, `kmers_getElem?_sub` (Lemma A.1), `enters_through_ends` and
  `two_le_length_of_isUnsafe` (Lemma A.2 (iv) and (i)): the walk `kmers k S` of a string whose
  `k`-mers are vertices follows a unitig `w` it meets, so if `S` shares a `k`-mer with `w` but
  `spell w` is not a substring of `S`, then `pre_k(S) = xᵢ` for some `1 ≤ i ≤ m` or
  `suf_k(S) = xⱼ` for some `j ≤ m - 1`; an unsafe unitig has at least two vertices.

## Implementation notes

* The source works over the alphabet `{A, C, G, T}`; here any alphabet with decidable equality
  will do. The results assume `1 ≤ k`.
* The source's corollary also says that the condition of Corollary 1 holds for at most one unitig.
  As stated this fails: `G_basic(sp_2(ACGAC))` is one circular unitig, and its unitigs
  `CG → GA → AC → CG` and `GA → AC → CG → GA` both spell strings that are not substrings of `ACGAC`
  (see the tests). `eq_of_isMaximalUnitig_of_not_infix` states the claim (derived) for maximal
  unitigs of a graph with no circular unitig.
* The genomic mechanism the source describes (a repeat whose copy boundaries are not sequenced)
  and its remedies are not formalized.

## References

* A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
  unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
  doi:10.1101/gr.276601.122: Methods (Preliminaries; Safety of unitigs), Theorem 1,
  Corollary 1, and Supplemental Material, Appendix A (Lemmas A.1–A.3).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly.UnsafeUnitigs

section Core

variable {β : Type*} {E : β → β → Prop} {w g : List β}

-- The forcing shape of a unitig `w` under a relation `E`.
private def Shape (E : β → β → Prop) (w : List β) : Prop :=
  (∀ (i : ℕ) (u y : β), w[i]? = some u → i + 1 < w.length → E u y → w[i + 1]? = some y) ∧
  (∀ (i : ℕ) (u y : β), w[i + 1]? = some u → E y u → w[i]? = some y) ∧
  (∀ (a b : ℕ) (u : β), w[a]? = some u → w[b]? = some u → a < b → a = 0 ∧ b + 1 = w.length)

-- Consecutive entries of `g` are related by `E`.
private def Linked (E : β → β → Prop) (g : List β) : Prop :=
  ∀ (t : ℕ) (a b : β), g[t]? = some a → g[t + 1]? = some b → E a b

private theorem exists_some {l : List β} {i : ℕ} (h : i < l.length) : ∃ v, l[i]? = some v :=
  ⟨l[i], List.getElem?_eq_getElem h⟩

private theorem lt_of_some {l : List β} {i : ℕ} {v : β} (h : l[i]? = some v) : i < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

private theorem fstar (hS : Shape E w) (hg : Linked E g) :
    ∀ (s t i : ℕ) (u : β), g[t]? = some u → w[i]? = some u → i + s < w.length →
      t + s < g.length → g[t + s]? = w[i + s]? := by
  intro s
  induction s with
  | zero => intro t i u ht hi _ _; simp [ht, hi]
  | succ s ih =>
    intro t i u ht hi h1 h2
    have e := ih t i u ht hi (by omega) (by omega)
    obtain ⟨v, hv⟩ := exists_some (show i + s < w.length by omega)
    obtain ⟨b, hb⟩ := exists_some (show t + s + 1 < g.length by omega)
    have hE : E v b := hg (t + s) v b (by rw [e, hv]) hb
    have := hS.1 (i + s) v b hv (by omega) hE
    rw [← Nat.add_assoc, ← Nat.add_assoc, hb, this]

private theorem bstar (hS : Shape E w) (hg : Linked E g) :
    ∀ (s t i : ℕ) (u : β), g[t]? = some u → w[i]? = some u → s ≤ t → s ≤ i →
      g[t - s]? = w[i - s]? := by
  intro s
  induction s with
  | zero => intro t i u ht hi _ _; simp [ht, hi]
  | succ s ih =>
    intro t i u ht hi h1 h2
    have e := ih t i u ht hi (by omega) (by omega)
    have hil := lt_of_some hi
    have htl := lt_of_some ht
    obtain ⟨v, hv⟩ := exists_some (show i - s < w.length by omega)
    obtain ⟨a, ha⟩ := exists_some (show t - (s + 1) < g.length by omega)
    have hE : E a v :=
      hg (t - (s + 1)) a v ha (by rw [show t - (s + 1) + 1 = t - s by omega, e, hv])
    have := hS.2.1 (i - (s + 1)) v a (by rw [show i - (s + 1) + 1 = i - s by omega, hv]) hE
    rw [ha, this]


open Classical in
private theorem count_eq_card [BEq β] [LawfulBEq β] (g : List β) (u : β) :
    g.count u = ((Finset.range g.length).filter fun t => g[t]? = some u).card := by
  induction g with
  | nil => simp
  | cons a g ih =>
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.count_cons, ih,
      Finset.card_filter]
    simp

private theorem two_le_count [BEq β] [LawfulBEq β] {g : List β} {u : β} {a b : ℕ}
    (ha : g[a]? = some u) (hb : g[b]? = some u) (hab : a ≠ b) : 2 ≤ g.count u := by
  classical
  rw [count_eq_card]
  calc 2 = ({a, b} : Finset ℕ).card := (Finset.card_pair hab).symm
    _ ≤ _ := Finset.card_le_card (by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_some ha), ha⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_some hb), hb⟩)

private theorem three_le_count [BEq β] [LawfulBEq β] {g : List β} {u : β} {a b c : ℕ}
    (ha : g[a]? = some u) (hb : g[b]? = some u) (hc : g[c]? = some u) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ g.count u := by
  classical
  rw [count_eq_card]
  calc 3 = ({a, b, c} : Finset ℕ).card :=
        (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩).symm
    _ ≤ _ := Finset.card_le_card (by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_some ha), ha⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_some hb), hb⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_some hc), hc⟩)

private theorem count_le_one [BEq β] [LawfulBEq β] {g : List β} {u : β} {a : ℕ}
    (h : ∀ t, g[t]? = some u → t = a) : g.count u ≤ 1 := by
  classical
  rw [count_eq_card]
  calc _ ≤ ({a} : Finset ℕ).card := Finset.card_le_card (by
          intro t ht
          simp only [Finset.mem_filter] at ht
          simp [h t ht.2])
    _ = 1 := Finset.card_singleton a

private theorem count_le_two [BEq β] [LawfulBEq β] {g : List β} {u : β} {a b : ℕ}
    (h : ∀ t, g[t]? = some u → t = a ∨ t = b) : g.count u ≤ 2 := by
  classical
  rw [count_eq_card]
  calc _ ≤ ({a, b} : Finset ℕ).card := Finset.card_le_card (by
          intro t ht
          simp only [Finset.mem_filter] at ht
          rcases h t ht.2 with h | h <;> simp [h])
    _ ≤ 2 := Finset.card_le_two

private theorem infix_of_occ {p : ℕ} (h : ∀ s < w.length, g[p + s]? = w[s]?) : w <:+: g := by
  have hw : w = (g.drop p).take w.length := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_take]
    split_ifs with hn
    · rw [List.getElem?_drop, h n hn]
    · rw [List.getElem?_eq_none (by omega)]
  rw [hw]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

private theorem occ_of_infix (h : w <:+: g) : ∃ p, ∀ s < w.length, g[p + s]? = w[s]? := by
  obtain ⟨l1, l2, rfl⟩ := h
  refine ⟨l1.length, fun s hs => ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hs]

private theorem infix_of_runs (hS : Shape E w) (hg : Linked E g) {t i : ℕ} {u : β}
    (ht : g[t]? = some u) (hi : w[i]? = some u) (hit : i ≤ t)
    (hend : t + (w.length - 1 - i) < g.length) : w <:+: g := by
  have hil := lt_of_some hi
  refine infix_of_occ (p := t - i) fun s hs => ?_
  by_cases hsi : s ≤ i
  · have := bstar hS hg (i - s) t i u ht hi (by omega) (by omega)
    rw [show t - i + s = t - (i - s) by omega, this, show i - (i - s) = s by omega]
  · have := fstar hS hg (s - i) t i u ht hi (by omega) (by omega)
    rw [show t - i + s = t + (s - i) by omega, this, show i + (s - i) = s by omega]

private theorem head_side [BEq β] [LawfulBEq β] (hS : Shape E w) (hg : Linked E g) (hno : ¬w <:+: g)
    {u : β} (hu : g[0]? = some u) {i : ℕ} (hi1 : 1 ≤ i) (hwi : w[i]? = some u) :
    g.count u = 1 ∨ ∃ v, g[g.length - 1]? = some v ∧ g.count u = 2 ∧ g.count v = 2 ∧
      ∃ j, i ≤ j ∧ j + 1 < w.length ∧ w[j]? = some v := by
  have hil := lt_of_some hwi
  have hgl := lt_of_some hu
  have key : ∀ r, 0 < r → g[r]? = some u →
      i ≤ r ∧ w.length ≤ i + r ∧ g.length ≤ r + (w.length - 1 - i) ∧
      g[g.length - 1]? = w[i + (g.length - 1 - r)]? := by
    intro r hr hgr
    have hrl := lt_of_some hgr
    have h1 : i ≤ r := by
      by_contra hc
      have := bstar hS hg r r i u hgr hwi le_rfl (by omega)
      rw [Nat.sub_self, hu] at this
      have := (hS.2.2 (i - r) i u this.symm hwi (by omega)).1
      omega
    have h2 : w.length ≤ i + r := by
      by_contra hc
      have := fstar hS hg r 0 i u hu hwi (by omega) (by omega)
      rw [Nat.zero_add, hgr] at this
      have := (hS.2.2 i (i + r) u hwi this.symm (by omega)).1
      omega
    have h3 : g.length ≤ r + (w.length - 1 - i) := by
      by_contra hc
      exact hno (infix_of_runs hS hg hgr hwi h1 (by omega))
    refine ⟨h1, h2, h3, ?_⟩
    have := fstar hS hg (g.length - 1 - r) r i u hgr hwi (by omega) (by omega)
    rwa [show r + (g.length - 1 - r) = g.length - 1 by omega] at this
  by_cases hc1 : g.count u ≤ 1
  · exact Or.inl (le_antisymm hc1 (List.count_pos_iff.2 (List.mem_of_getElem? hu)))
  right
  obtain ⟨q, hq0, hqu⟩ : ∃ q, 0 < q ∧ g[q]? = some u := by
    by_contra hc
    push Not at hc
    exact hc1 (count_le_one (a := 0) fun t ht => by
      by_contra h0
      exact hc t (by omega) ht)
  obtain ⟨hq1, hq2, hq3, hlast⟩ := key q hq0 hqu
  have hql := lt_of_some hqu
  obtain ⟨v, hv⟩ := exists_some (show i + (g.length - 1 - q) < w.length by omega)
  have hgv : g[g.length - 1]? = some v := by rw [hlast, hv]
  have posu : ∀ r, g[r]? = some u → r = 0 ∨ r = q := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with h | h
    · exact Or.inl h
    · right
      obtain ⟨_, _, hr3, hrl⟩ := key r h hr
      have hrl' := lt_of_some hr
      have e : w[i + (g.length - 1 - r)]? = some v := by rw [← hrl, hgv]
      rcases lt_trichotomy (i + (g.length - 1 - r)) (i + (g.length - 1 - q)) with hlt | heq | hgt
      · have := (hS.2.2 _ _ v e hv hlt).1; omega
      · omega
      · have := (hS.2.2 _ _ v hv e hgt).1; omega
  have hcu : g.count u = 2 :=
    le_antisymm (count_le_two posu) (two_le_count hu hqu (by omega))
  have hfirst : g[g.length - 1 - q]? = some v := by
    have := fstar hS hg (g.length - 1 - q) 0 i u hu hwi (by omega) (by omega)
    rw [Nat.zero_add, hv] at this
    exact this
  have posv : ∀ r, g[r]? = some v → r = g.length - 1 - q ∨ r = g.length - 1 := by
    intro r hr
    have hrl := lt_of_some hr
    by_cases hrj : r < i + (g.length - 1 - q)
    · left
      have := bstar hS hg r r _ v hr hv le_rfl (by omega)
      rw [Nat.sub_self, hu] at this
      rcases lt_trichotomy (i + (g.length - 1 - q) - r) i with hlt | heq | hgt
      · have := (hS.2.2 _ _ u this.symm hwi hlt).1; omega
      · omega
      · have := (hS.2.2 _ _ u hwi this.symm hgt).1; omega
    · right
      have := bstar hS hg (g.length - 1 - q) r _ v hr hv (by omega) (by omega)
      rw [show i + (g.length - 1 - q) - (g.length - 1 - q) = i by omega, hwi] at this
      rcases posu _ this with h | h <;> omega
  exact ⟨v, hgv, hcu, le_antisymm (count_le_two posv) (two_le_count hfirst hgv (by omega)),
    i + (g.length - 1 - q), by omega, by omega, hv⟩

private theorem shape_reverse (hS : Shape E w) : Shape (flip E) w.reverse := by
  refine ⟨fun i u y hi hlt hE => ?_, fun i u y hi hE => ?_, fun a b u ha hb hab => ?_⟩
  · simp only [List.length_reverse] at hlt
    rw [List.getElem?_reverse (by omega)] at hi ⊢
    exact hS.2.1 (w.length - 1 - (i + 1)) u y
      (by rw [show w.length - 1 - (i + 1) + 1 = w.length - 1 - i by omega]; exact hi) hE
  · have hl := lt_of_some hi
    simp only [List.length_reverse] at hl
    rw [List.getElem?_reverse (by omega)] at hi ⊢
    have := hS.1 (w.length - 1 - (i + 1)) u y hi (by omega) hE
    rwa [show w.length - 1 - (i + 1) + 1 = w.length - 1 - i by omega] at this
  · have hal := lt_of_some ha
    have hbl := lt_of_some hb
    simp only [List.length_reverse] at hal hbl ⊢
    rw [List.getElem?_reverse hal] at ha
    rw [List.getElem?_reverse hbl] at hb
    have := hS.2.2 _ _ u hb ha (by omega)
    omega

private theorem linked_reverse (hg : Linked E g) : Linked (flip E) g.reverse := by
  intro t a b ha hb
  have hbl := lt_of_some hb
  simp only [List.length_reverse] at hbl
  rw [List.getElem?_reverse (by omega)] at ha hb
  exact hg (g.length - 1 - (t + 1)) b a hb
    (by rw [show g.length - 1 - (t + 1) + 1 = g.length - 1 - t by omega]; exact ha)

-- The abstract form of the four cases.
private def ACase [BEq β] [LawfulBEq β] (w g : List β) (u v : β) : Prop :=
  (∀ x ∈ w, x ∉ g) ∨
  (g.count u = 1 ∧ ∃ i < w.length, 1 ≤ i ∧ w[i]? = some u) ∨
  (g.count v = 1 ∧ ∃ j < w.length - 1, w[j]? = some v) ∨
  (g.count u = 2 ∧ g.count v = 2 ∧
    ∃ i < w.length, ∃ j < w.length - 1, 1 ≤ i ∧ i ≤ j ∧ w[i]? = some u ∧ w[j]? = some v)

private theorem not_infix_iff_aCase [BEq β] [LawfulBEq β] (hS : Shape E w) (hg : Linked E g)
    (hne : w ≠ []) {u v : β} (hu : g[0]? = some u) (hv : g[g.length - 1]? = some v) :
    ¬w <:+: g ↔ ACase w g u v := by
  have hgl := lt_of_some hu
  constructor
  · intro hno
    by_cases h1 : ∀ x ∈ w, x ∉ g
    · exact Or.inl h1
    push Not at h1
    obtain ⟨x, hxw, hxg⟩ := h1
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hxw
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hxg
    have hil := lt_of_some hi
    have htl := lt_of_some ht
    have hside : (∃ i', 1 ≤ i' ∧ w[i']? = some u) ∨
        (∃ j', j' + 1 < w.length ∧ w[j']? = some v) := by
      by_contra hc
      simp only [not_or, not_exists, not_and] at hc
      have hit : i ≤ t := by
        by_contra h
        have := bstar hS hg t t i x ht hi le_rfl (by omega)
        rw [Nat.sub_self, hu] at this
        exact hc.1 (i - t) (by omega) this.symm
      have hend : t + (w.length - 1 - i) < g.length := by
        by_contra h
        have := fstar hS hg (g.length - 1 - t) t i x ht hi (by omega) (by omega)
        rw [show t + (g.length - 1 - t) = g.length - 1 by omega, hv] at this
        exact hc.2 (i + (g.length - 1 - t)) (by omega) this.symm
      exact hno (infix_of_runs hS hg ht hi hit hend)
    rcases hside with ⟨i', hi1, hi'⟩ | ⟨j', hj1, hj'⟩
    · rcases head_side hS hg hno hu hi1 hi' with h | ⟨v', hv', hcu, hcv, j, hij, hj, hwj⟩
      · exact Or.inr (Or.inl ⟨h, i', lt_of_some hi', hi1, hi'⟩)
      · rw [hv] at hv'
        cases hv'
        exact Or.inr (Or.inr (Or.inr
          ⟨hcu, hcv, i', lt_of_some hi', j, by omega, hi1, hij, hi', hwj⟩))
    · have hu' : g.reverse[0]? = some v := by
        rw [List.getElem?_reverse (by omega)]; simpa using hv
      have hwi' : w.reverse[w.length - 1 - j']? = some v := by
        rw [List.getElem?_reverse (by omega),
          show w.length - 1 - (w.length - 1 - j') = j' by omega]
        exact hj'
      have hno' : ¬w.reverse <:+: g.reverse := by rwa [List.reverse_infix]
      rcases head_side (shape_reverse hS) (linked_reverse hg) hno' hu' (by omega) hwi' with
        h | ⟨u', hu'', hcv, hcu, j, hij, hj, hwj⟩
      · rw [List.count_reverse] at h
        exact Or.inr (Or.inr (Or.inl ⟨h, j', by omega, hj'⟩))
      · rw [List.count_reverse] at hcv hcu
        simp only [List.length_reverse] at hu''
        rw [List.getElem?_reverse (by omega), Nat.sub_self] at hu''
        rw [hu] at hu''
        cases hu''
        simp only [List.length_reverse] at hj hij
        rw [List.getElem?_reverse (by omega)] at hwj
        exact Or.inr (Or.inr (Or.inr ⟨hcu, hcv, w.length - 1 - j, by omega, j', by omega,
          by omega, by omega, hwj, hj'⟩))
  · intro hcase hinf
    obtain ⟨p, hp⟩ := occ_of_infix hinf
    have hw0 : 0 < w.length := List.length_pos_iff.2 hne
    have hpl := lt_of_some (show g[p + (w.length - 1)]? = some w[w.length - 1] by
      rw [hp _ (by omega)]; exact List.getElem?_eq_getElem (by omega))
    rcases hcase with h1 | ⟨hc, i, hil, hi1, hi⟩ | ⟨hc, j, hjl, hj⟩ |
        ⟨hcu, hcv, i, hil, j, hjl, hi1, hij, hi, hj⟩
    · have := hp 0 hw0
      rw [Nat.add_zero, List.getElem?_eq_getElem hw0] at this
      exact h1 _ (List.getElem_mem hw0) (List.mem_of_getElem? this)
    · have := two_le_count hu (show g[p + i]? = some u by rw [hp i hil, hi]) (by omega)
      omega
    · have := two_le_count hv (show g[p + j]? = some v by rw [hp j (by omega), hj]) (by omega)
      omega
    · have h1 : g[j - i]? = some v := by
        have := fstar hS hg (j - i) 0 i u hu hi (by omega) (by omega)
        rwa [Nat.zero_add, show i + (j - i) = j by omega, hj] at this
      have := three_le_count h1 (show g[p + j]? = some v by rw [hp j (by omega), hj]) hv
        (by omega) (by omega) (by omega)
      omega

private theorem start_once [BEq β] [LawfulBEq β] (hS : Shape E w) (hg : Linked E g)
    (hall : ∀ x ∈ w, x ∈ g) {u : β} (hu : g[0]? = some u) (hc : g.count u = 1) {i : ℕ}
    (hi1 : 1 ≤ i) (hwi : w[i]? = some u) :
    ∃ y, w[i - 1]? = some y ∧ g[g.length - 1]? = some y ∧ g.count y = 1 := by
  have hil := lt_of_some hwi
  obtain ⟨y, hy⟩ := exists_some (show i - 1 < w.length by omega)
  have pos : ∀ r, g[r]? = some y → r = g.length - 1 := by
    intro r hr
    have hrl := lt_of_some hr
    by_contra hne
    obtain ⟨b, hb⟩ := exists_some (show r + 1 < g.length by omega)
    have := hS.1 (i - 1) y b hy (by omega) (hg r y b hr hb)
    rw [show i - 1 + 1 = i by omega, hwi] at this
    have hub := Option.some.inj this
    subst hub
    have := two_le_count hu hb (by omega)
    omega
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 (hall y (List.mem_of_getElem? hy))
  have := pos r hr
  subst this
  exact ⟨y, hy, hr, le_antisymm (count_le_one pos) (List.count_pos_iff.2 (List.mem_of_getElem? hr))⟩

private theorem end_once [BEq β] [LawfulBEq β] (hS : Shape E w) (hg : Linked E g)
    (hall : ∀ x ∈ w, x ∈ g) {v : β} (hv : g[g.length - 1]? = some v) (hc : g.count v = 1)
    {j : ℕ} (hj : j + 1 < w.length) (hwj : w[j]? = some v) :
    ∃ y, w[j + 1]? = some y ∧ g[0]? = some y ∧ g.count y = 1 := by
  obtain ⟨y, hy⟩ := exists_some hj
  have pos : ∀ r, g[r]? = some y → r = 0 := by
    intro r hr
    have hrl := lt_of_some hr
    by_contra hne
    obtain ⟨a, ha⟩ := exists_some (show r - 1 < g.length by omega)
    have := hS.2.1 j y a hy (hg (r - 1) a y ha (by rw [show r - 1 + 1 = r by omega]; exact hr))
    rw [hwj] at this
    have hva := Option.some.inj this
    subst hva
    have := two_le_count hv ha (by omega)
    omega
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 (hall y (List.mem_of_getElem? hy))
  have := pos r hr
  subst this
  exact ⟨y, hy, hr, le_antisymm (count_le_one pos) (List.count_pos_iff.2 (List.mem_of_getElem? hr))⟩

end Core

section Kmers

variable {α : Type*}

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers kmerEdge zip_tail_kmers deBruijnEdges)

-- The `n`-th `k`-mer of `x`, if any.
theorem getElem?_kmers (k : ℕ) (x : List α) (n : ℕ) :
    (kmers k x)[n]? = if n + k ≤ x.length then some ((x.drop n).take k) else none := by
  by_cases h : n + k ≤ x.length
  · unfold kmers
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp [h]
  · rw [List.getElem?_eq_none (by simp [kmers]; omega)]
    simp [h]

private theorem kmers_window (k : ℕ) (S : List α) (p L n : ℕ) (h : p + L ≤ S.length) :
    (kmers k ((S.drop p).take L))[n]? = if n + k ≤ L then (kmers k S)[p + n]? else none := by
  rw [getElem?_kmers, getElem?_kmers]
  have hl : ((S.drop p).take L).length = L := by simp; omega
  rw [hl]
  by_cases h1 : n + k ≤ L
  · simp only [h1, ↓reduceIte, show p + n + k ≤ S.length by omega, List.drop_take,
      List.take_take, List.drop_drop]
    congr 2
    omega
  · simp [h1]

private theorem mem_kmers_length {k : ℕ} {S x : List α} (hx : x ∈ kmers k S) :
    x.length = k := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  rw [getElem?_kmers] at hn
  split_ifs at hn with h
  · cases hn
    simp
    omega

private theorem kmers_isChain (k : ℕ) (S : List α) :
    (kmers k S).IsChain (fun u v => (kmerEdge u).2 = (kmerEdge v).1) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hz := zip_tail_kmers (k + 1) (by omega) S
  simp only [Nat.add_sub_cancel] at hz
  have hlen : i < ((kmers k S).zip (kmers k S).tail).length := by
    simp only [List.length_zip, List.length_tail]
    omega
  have e := List.getElem_of_eq hz hlen
  simp only [List.getElem_zip, List.getElem_tail, deBruijnEdges, List.getElem_map, kmerEdge,
    Prod.mk.injEq] at e
  simp only [kmerEdge]
  rw [e.1, e.2, List.tail_dropLast]

end Kmers

section Unitigs

variable {α : Type*} [DecidableEq α]

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers spell kmerEdge zip_tail_kmers deBruijnEdges
  spell_kmers)
open Cslib.Bioinformatics.Assembly.CompactedDeBruijn (deBruijnAdj inDeg outDeg Forced IsWalk
  IsNonBranching IsCircular eq_of_forced_of_adj eq_of_forced_of_adj' kmers_spell_of_isChain)

/-- **`k`-mer set of a set of strings.** For a finite set `𝒮` of strings, `kmerSet k 𝒮` is
`sp_k(𝒮)`, the set of the length-`k` windows `kmers k S` of the strings `S ∈ 𝒮`. The basic de Bruijn
graph `G_basic(sp_k(𝒮))` is `CompactedDeBruijn.deBruijnAdj (kmerSet k 𝒮)`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Strings; Safety of unitigs). -/
def kmerSet (k : ℕ) (𝒮 : Finset (List α)) : Finset (List α) :=
  𝒮.biUnion fun S => (kmers k S).toFinset

/-- **Number of occurrences.** `occ y x` is `occ_y(x)`, the number of positions `i` with
`x = y[i, i + |x|)`, overlapping occurrences counted: the number of entries of `kmers |x| y` equal
to `x`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Strings). -/
def occ (y x : List α) : ℕ := (kmers x.length y).count x

/-- **Periodic cycle.** A walk `w = (x₀, …, xₙ)` is a simple periodic cycle when for some `i` with
`0 < i ≤ n - 1` the vertices `x₀, …, x_{i-1}` are pairwise distinct and `x_j = x_{j mod i}` for
every `j ≤ n`: the walk goes around the simple cycle `(x₀, …, x_i)`, `x_i = x₀`, and keeps on
looping around it, the last round possibly partial. The source's formal clause takes
`0 ≤ i ≤ n - 1` and asks that `x_{i+1}, …, x_n` repeat `x₀, …, x_i`; it is read here with the cycle
closing at `x_i = x₀`, so a walk that goes once around a cycle (`x_n = x₀`) is no periodic cycle and
can be a circular unitig, the kind that the source's Theorem 2 rules out by hypothesis.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in directed graphs). -/
def IsPeriodicCycle (w : List (List α)) : Prop :=
  ∃ i < w.length, 0 < i ∧ i + 1 < w.length ∧ (w.take i).Nodup ∧
    ∀ j < w.length, w[j]? = w[j % i]?

instance (w : List (List α)) : Decidable (IsPeriodicCycle w) := by
  unfold IsPeriodicCycle
  infer_instance

/-- **Unitig.** For a finite set `K` of words, a walk `w = (x₀, …, x_m)` of the basic de Bruijn
graph `G_basic(K)` (`CompactedDeBruijn.IsWalk K w`: a nonempty list of elements of `K`, each joined
to the next by an edge `CompactedDeBruijn.deBruijnAdj K`) that is not a periodic cycle
(`IsPeriodicCycle`) and in which `d⁻(xᵢ) = 1` for `1 ≤ i ≤ m` and `d⁺(xᵢ) = 1` for `0 ≤ i ≤ m - 1`,
with the in- and out-degrees `CompactedDeBruijn.inDeg K` and `CompactedDeBruijn.outDeg K` of
`G_basic(K)`. A unitig need not be maximal (`IsMaximalUnitig`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in directed graphs). -/
def IsUnitig (K : Finset (List α)) (w : List (List α)) : Prop :=
  IsWalk K w ∧ ¬IsPeriodicCycle w ∧
    (∀ i < w.length, 0 < i → ∀ x ∈ w[i]?, inDeg K x = 1) ∧
    (∀ i < w.length - 1, ∀ x ∈ w[i]?, outDeg K x = 1)

instance (K : Finset (List α)) (w : List (List α)) : Decidable (IsUnitig K w) := by
  unfold IsUnitig
  infer_instance

/-- **Unsafe unitig.** For a finite set `𝒮` of strings, the sequenced segments, a walk `w` is unsafe
when its spelling `spell w` (`DeBruijn.spell`: the first vertex followed by the last letter of each
later vertex) is a contiguous substring of no `S ∈ 𝒮`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs). -/
def IsUnsafe (𝒮 : Finset (List α)) (w : List (List α)) : Prop :=
  ∀ S ∈ 𝒮, ¬spell w <:+: S

instance (𝒮 : Finset (List α)) (w : List (List α)) : Decidable (IsUnsafe 𝒮 w) := by
  unfold IsUnsafe
  infer_instance

/-- **The four cases of the unsafe-unitig theorem.** For a walk `w = (x₀, …, x_m)` and a string `S`
with `pre_k(S) = S.take k`, `suf_k(S) = S.drop (S.length - k)` and occurrence counts `occ S`, one
of: (1) no `xᵢ` is a `k`-mer of `S` (an entry of `kmers k S`); (2) `occ_S(pre_k(S)) = 1` and
`pre_k(S) = xᵢ` for some `1 ≤ i ≤ m`; (3) `occ_S(suf_k(S)) = 1` and `suf_k(S) = xⱼ` for some `0 ≤ j
≤ m - 1`; (4) `occ_S(pre_k(S)) = occ_S(suf_k(S)) = 2` and `pre_k(S) = xᵢ`, `suf_k(S) = xⱼ` for some
`1 ≤ i ≤ j ≤ m - 1`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Theorem 1. -/
def UnsafeCase (k : ℕ) (w : List (List α)) (S : List α) : Prop :=
  (∀ x ∈ w, x ∉ kmers k S) ∨
  (occ S (S.take k) = 1 ∧ ∃ i < w.length, 1 ≤ i ∧ w[i]? = some (S.take k)) ∨
  (occ S (S.drop (S.length - k)) = 1 ∧
    ∃ j < w.length - 1, w[j]? = some (S.drop (S.length - k))) ∨
  (occ S (S.take k) = 2 ∧ occ S (S.drop (S.length - k)) = 2 ∧
    ∃ i < w.length, ∃ j < w.length - 1, 1 ≤ i ∧ i ≤ j ∧ w[i]? = some (S.take k) ∧
      w[j]? = some (S.drop (S.length - k)))

instance (k : ℕ) (w : List (List α)) (S : List α) : Decidable (UnsafeCase k w S) := by
  unfold UnsafeCase
  infer_instance

private theorem linked_of_isChain {β : Type*} {R : β → β → Prop} {l : List β}
    (h : l.IsChain R) : Linked R l := by
  intro t a b ha hb
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact List.isChain_iff_getElem.1 h t h2

private theorem shift_fwd {β : Type*} {E : β → β → Prop} {w : List β}
    (hf : ∀ (i : ℕ) (u y : β), w[i]? = some u → i + 1 < w.length → E u y → w[i + 1]? = some y)
    (hl : Linked E w) :
    ∀ (s x y : ℕ) (u : β), w[x]? = some u → w[y]? = some u → x + s < w.length →
      y + s < w.length → w[x + s]? = w[y + s]? := by
  intro s
  induction s with
  | zero => intro x y u hx hy _ _; simp [hx, hy]
  | succ s ih =>
    intro x y u hx hy h1 h2
    have e := ih x y u hx hy (by omega) (by omega)
    obtain ⟨v, hv⟩ := exists_some (show y + s < w.length by omega)
    obtain ⟨b, hb⟩ := exists_some (show x + s + 1 < w.length by omega)
    have hE : E v b := hl (x + s) v b (by rw [e, hv]) hb
    have := hf (y + s) v b hv (by omega) hE
    rw [← Nat.add_assoc, ← Nat.add_assoc, hb, this]

private theorem shift_bwd {β : Type*} {E : β → β → Prop} {w : List β}
    (hb : ∀ (i : ℕ) (u y : β), w[i + 1]? = some u → E y u → w[i]? = some y)
    (hl : Linked E w) :
    ∀ (s x y : ℕ) (u : β), w[x]? = some u → w[y]? = some u → s ≤ x → s ≤ y →
      w[x - s]? = w[y - s]? := by
  intro s
  induction s with
  | zero => intro x y u hx hy _ _; simp [hx, hy]
  | succ s ih =>
    intro x y u hx hy h1 h2
    have e := ih x y u hx hy (by omega) (by omega)
    have hyl := lt_of_some hy
    have hxl := lt_of_some hx
    obtain ⟨v, hv⟩ := exists_some (show y - s < w.length by omega)
    obtain ⟨a, ha⟩ := exists_some (show x - (s + 1) < w.length by omega)
    have hE : E a v := hl (x - (s + 1)) a v ha
      (by rw [show x - (s + 1) + 1 = x - s by omega, e, hv])
    have := hb (y - (s + 1)) v a (by rw [show y - (s + 1) + 1 = y - s by omega, hv]) hE
    rw [ha, this]

omit [DecidableEq α] in
private theorem rep_of_not_periodic {E : List α → List α → Prop} {w : List (List α)}
    (hf : ∀ (i : ℕ) (u y : List α), w[i]? = some u → i + 1 < w.length → E u y →
      w[i + 1]? = some y)
    (hb : ∀ (i : ℕ) (u y : List α), w[i + 1]? = some u → E y u → w[i]? = some y)
    (hl : Linked E w) (hp : ¬IsPeriodicCycle w) :
    ∀ (a b : ℕ) (u : List α), w[a]? = some u → w[b]? = some u → a < b →
      a = 0 ∧ b + 1 = w.length := by
  intro a b u ha hb' hab
  have hbl := lt_of_some hb'
  have h0 : w[0]? = w[b - a]? := by
    have := shift_bwd hb hl a a b u ha hb' le_rfl (by omega)
    rwa [Nat.sub_self] at this
  by_contra hc
  have hd : b - a + 1 < w.length := by omega
  have hex : ∃ n, 0 < n ∧ w[n]? = w[0]? := ⟨b - a, by omega, h0.symm⟩
  classical
  apply hp
  have hi0 := Nat.find_spec hex
  have hle : Nat.find hex ≤ b - a := Nat.find_min' hex ⟨by omega, h0.symm⟩
  obtain ⟨u0, hu0⟩ := exists_some (show 0 < w.length by omega)
  refine ⟨Nat.find hex, by omega, hi0.1, by omega, ?_, ?_⟩
  · rw [List.nodup_iff_getElem?_ne_getElem?]
    intro p q hpq hq e
    simp only [List.length_take] at hq
    rw [List.getElem?_take, List.getElem?_take] at e
    simp only [show p < Nat.find hex by omega, show q < Nat.find hex by omega, ↓reduceIte] at e
    obtain ⟨z, hz⟩ := exists_some (show p < w.length by omega)
    have := shift_bwd hb hl p p q z hz (by rw [← e, hz]) le_rfl (by omega)
    rw [Nat.sub_self] at this
    exact Nat.find_min hex (show q - p < Nat.find hex by omega) ⟨by omega, this.symm⟩
  · intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hlt : j < Nat.find hex
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [Nat.mod_eq_sub_mod (by omega), ← ih (j - Nat.find hex) (by omega) (by omega)]
        have := shift_fwd hf hl (j - Nat.find hex) (Nat.find hex) 0 u0 (by rw [hi0.2, hu0])
          hu0 (by omega) (by omega)
        rwa [show Nat.find hex + (j - Nat.find hex) = j by omega, Nat.zero_add] at this

private theorem shape_of_isUnitig {K : Finset (List α)} {w : List (List α)}
    (hw : IsUnitig K w) : Shape (deBruijnAdj K) w := by
  obtain ⟨⟨hne, hmem, hch⟩, hp, hin, hout⟩ := hw
  have hl := linked_of_isChain hch
  have hf : ∀ (i : ℕ) (u y : List α), w[i]? = some u → i + 1 < w.length →
      deBruijnAdj K u y → w[i + 1]? = some y := by
    intro i u y hu hi hE
    obtain ⟨v, hv⟩ := exists_some hi
    have hF : Forced K u v :=
      ⟨hl i u v hu hv, hout i (by omega) u hu, hin (i + 1) hi (by omega) v hv⟩
    rw [hv, eq_of_forced_of_adj hF hE]
  have hb : ∀ (i : ℕ) (u y : List α), w[i + 1]? = some u → deBruijnAdj K y u →
      w[i]? = some y := by
    intro i u y hu hE
    have hil := lt_of_some hu
    obtain ⟨v, hv⟩ := exists_some (show i < w.length by omega)
    have hF : Forced K v u :=
      ⟨hl i v u hv hu, hout i (by omega) v hv, hin (i + 1) hil (by omega) u hu⟩
    rw [hv, eq_of_forced_of_adj' hF hE]
  exact ⟨hf, hb, rep_of_not_periodic hf hb hl hp⟩


omit [DecidableEq α] in
/-- **Substring versus subwalk.** Let `1 ≤ k` and let `w` be a nonempty list of words of length `k`
in which each word `x` and the next word `y` overlap in `k - 1` letters, `x.tail = y.dropLast`. Then
`spell w` is a substring of a string `S` iff `w` is a contiguous sublist of the walk `kmers k S` of
the `k`-mers of `S`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs: w is unsafe iff it is not a subwalk of a walk
that corresponds to a string in 𝒮). -/
theorem spell_infix_iff {k : ℕ} (hk : 1 ≤ k) {w : List (List α)} (hne : w ≠ [])
    (hlen : ∀ x ∈ w, x.length = k)
    (hch : w.IsChain fun u v => (kmerEdge u).2 = (kmerEdge v).1) (S : List α) :
    spell w <:+: S ↔ w <:+: kmers k S := by
  obtain ⟨hks, hsl⟩ := kmers_spell_of_isChain k hk w hne hlen hch
  have hw0 : 0 < w.length := List.length_pos_iff.2 hne
  constructor
  · intro h
    obtain ⟨p, hp⟩ := occ_of_infix h
    have hpl : p + (spell w).length ≤ S.length := by
      have := hp ((spell w).length - 1) (by omega)
      have h2 := lt_of_some (show S[p + ((spell w).length - 1)]? =
        some (spell w)[(spell w).length - 1] by
          rw [this]; exact List.getElem?_eq_getElem (by omega))
      omega
    have he : spell w = (S.drop p).take (spell w).length := by
      apply List.ext_getElem?
      intro n
      rw [List.getElem?_take]
      split_ifs with hn
      · rw [List.getElem?_drop, hp n hn]
      · rw [List.getElem?_eq_none (by omega)]
    refine infix_of_occ (p := p) fun s hs => ?_
    have := kmers_window k S p (spell w).length s hpl
    rw [← he, hks] at this
    simp only [show s + k ≤ (spell w).length by omega, ↓reduceIte] at this
    exact this.symm
  · intro h
    obtain ⟨p, hp⟩ := occ_of_infix h
    have hpl : p + (k + w.length - 1) ≤ S.length := by
      have := hp (w.length - 1) (by omega)
      rw [getElem?_kmers, List.getElem?_eq_getElem (show w.length - 1 < w.length by omega)]
        at this
      split_ifs at this with h1
      omega
    have he : kmers k ((S.drop p).take (k + w.length - 1)) = w := by
      apply List.ext_getElem?
      intro n
      rw [kmers_window k S p _ n hpl]
      split_ifs with h1
      · exact hp n (by omega)
      · rw [List.getElem?_eq_none (by omega)]
    have hsp : spell w = (S.drop p).take (k + w.length - 1) := by
      have := spell_kmers (k + 1) (by omega) ((S.drop p).take (k + w.length - 1)) (by simp; omega)
      rw [Nat.add_sub_cancel, he] at this
      exact this
    rw [hsp]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
private theorem length_of_mem_kmerSet {k : ℕ} {𝒮 : Finset (List α)} {x : List α}
    (hx : x ∈ kmerSet k 𝒮) : x.length = k := by
  obtain ⟨S, -, hx⟩ := Finset.mem_biUnion.1 hx
  exact mem_kmers_length (List.mem_toFinset.1 hx)

-- Membership in `sp_k(𝒮)`.
theorem mem_kmerSet {k : ℕ} {𝒮 : Finset (List α)} {x : List α} :
    x ∈ kmerSet k 𝒮 ↔ ∃ S ∈ 𝒮, x ∈ kmers k S := by
  simp [kmerSet]


omit [DecidableEq α] in
private theorem segment_head {k : ℕ} {S : List α} (hSk : k ≤ S.length) :
    (kmers k S)[0]? = some (S.take k) := by
  rw [getElem?_kmers]
  simp [hSk]

omit [DecidableEq α] in
private theorem segment_last {k : ℕ} {S : List α} (hSk : k ≤ S.length) :
    (kmers k S)[(kmers k S).length - 1]? = some (S.drop (S.length - k)) := by
  have hgl : (kmers k S).length = S.length + 1 - k := by simp [kmers]
  rw [getElem?_kmers, hgl]
  simp only [show S.length + 1 - k - 1 = S.length - k by omega]
  simp only [show S.length - k + k ≤ S.length by omega, ↓reduceIte]
  rw [List.take_of_length_le (by simp; omega)]

private theorem occ_eq_count {k : ℕ} {S x : List α} (hx : x.length = k) :
    occ S x = (kmers k S).count x := by
  unfold occ
  rw [hx]

omit [DecidableEq α] in
private theorem linked_kmers {k : ℕ} {K : Finset (List α)} {S : List α}
    (hS : ∀ x ∈ kmers k S, x ∈ K) : Linked (deBruijnAdj K) (kmers k S) := fun t a b ha hb =>
  ⟨hS a (List.mem_of_getElem? ha), hS b (List.mem_of_getElem? hb),
    linked_of_isChain (kmers_isChain k S) t a b ha hb⟩

private theorem unitig_overlaps {K : Finset (List α)} {w : List (List α)}
    (hw : IsUnitig K w) : w.IsChain fun u v => (kmerEdge u).2 = (kmerEdge v).1 :=
  hw.1.2.2.imp fun _ _ h => h.2.2

/-- **Unsafe unitigs, one string at a time.** Let `1 ≤ k`, let `K` be a finite set of words of
length `k`, let `w = (x₀, …, x_m)` be a unitig of `G_basic(K)` (`IsUnitig K w`), and let `S` be a
string whose `k`-mers all lie in `K`. Then `spell w` is not a substring of `S` iff `S` satisfies one
of the four cases `UnsafeCase k w S`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Theorem 1 and its proof in Supplemental Material, Appendix A, which
treats each segment separately. -/
theorem not_infix_iff_unsafeCase {k : ℕ} (hk : 1 ≤ k) {K : Finset (List α)}
    (hK : ∀ x ∈ K, x.length = k) {w : List (List α)} (hw : IsUnitig K w) {S : List α}
    (hS : ∀ x ∈ kmers k S, x ∈ K) : ¬spell w <:+: S ↔ UnsafeCase k w S := by
  have hne : w ≠ [] := hw.1.1
  have hlen : ∀ x ∈ w, x.length = k := fun x hx => hK x (hw.1.2.1 x hx)
  rw [spell_infix_iff hk hne hlen (unitig_overlaps hw)]
  by_cases hSk : k ≤ S.length
  · rw [not_infix_iff_aCase (shape_of_isUnitig hw) (linked_kmers hS) hne (segment_head hSk)
      (segment_last hSk)]
    unfold ACase UnsafeCase
    rw [occ_eq_count (k := k) (by rw [List.length_take]; omega),
      occ_eq_count (k := k) (by rw [List.length_drop]; omega)]
  · have h0 : kmers k S = [] := by
      unfold kmers
      rw [List.map_eq_nil_iff, List.range_eq_nil]
      omega
    rw [h0, List.infix_nil]
    simp only [hne, not_false_eq_true, true_iff]
    exact Or.inl fun x _ => by rw [h0]; exact List.not_mem_nil

/-- **Unsafe unitigs under incomplete coverage (Theorem 1).** Let `1 ≤ k`, let `𝒮` be a finite set
of strings (for error-free reads, the sequenced segments) and let `w = (x₀, …, x_m)` be a unitig of
`G_basic(sp_k(𝒮))` (`IsUnitig (kmerSet k 𝒮) w`). Then `w` is unsafe (`IsUnsafe 𝒮 w`: `spell w` is a
substring of no `S ∈ 𝒮`) iff every `S ∈ 𝒮` satisfies one of the four cases `UnsafeCase k w S`: `S`
has no `k`-mer of `w`; `occ_S(pre_k(S)) = 1` and `pre_k(S) = xᵢ` with `1 ≤ i ≤ m`; `occ_S(suf_k(S))
= 1` and `suf_k(S) = xⱼ` with `0 ≤ j ≤ m - 1`; or `occ_S(pre_k(S)) = occ_S(suf_k(S)) = 2`, `pre_k(S)
= xᵢ` and `suf_k(S) = xⱼ` with `1 ≤ i ≤ j ≤ m - 1`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Theorem 1, and Supplemental Material,
Appendix A. -/
theorem isUnsafe_iff {k : ℕ} (hk : 1 ≤ k) {𝒮 : Finset (List α)} {w : List (List α)}
    (hw : IsUnitig (kmerSet k 𝒮) w) : IsUnsafe 𝒮 w ↔ ∀ S ∈ 𝒮, UnsafeCase k w S := by
  have hK : ∀ x ∈ kmerSet k 𝒮, x.length = k := by
    intro x hx
    obtain ⟨S, -, hx⟩ := Finset.mem_biUnion.1 hx
    exact mem_kmers_length (List.mem_toFinset.1 hx)
  exact forall₂_congr fun S hS => not_infix_iff_unsafeCase hk hK hw fun x hx =>
    Finset.mem_biUnion.2 ⟨S, hS, List.mem_toFinset.2 hx⟩

/-- **A string's walk follows a unitig forward (Lemma A.1 (i)).** Let `w = (x₀, …, x_m)` be a unitig
of `G_basic(K)` and `S` a string whose `k`-mers lie in `K`, with walk `g = kmers k S`. If `g_t =
xᵢ`, then `g_{t+s} = x_{i+s}` for every `s` with `i + s ≤ m` and `t + s < |g|`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Supplemental Material, Appendix A, Lemma A.1 (i), stated here with the
bound `t + s < |g|` in place of the hypothesis on `suf_k(S)`. -/
theorem kmers_getElem?_add {k : ℕ} {K : Finset (List α)} {w : List (List α)}
    (hw : IsUnitig K w) {S : List α} (hS : ∀ x ∈ kmers k S, x ∈ K) {t i : ℕ} {u : List α}
    (ht : (kmers k S)[t]? = some u) (hi : w[i]? = some u) (s : ℕ) (his : i + s < w.length)
    (hts : t + s < (kmers k S).length) : (kmers k S)[t + s]? = w[i + s]? :=
  fstar (shape_of_isUnitig hw) (linked_kmers hS) s t i u ht hi his hts

/-- **A string's walk follows a unitig backward (Lemma A.1 (ii)).** Let `w = (x₀, …, x_m)` be a
unitig of `G_basic(K)` and `S` a string whose `k`-mers lie in `K`, with walk `g = kmers k S`. If
`g_t = xᵢ`, then `g_{t-s} = x_{i-s}` for every `s ≤ t` with `s ≤ i`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Supplemental Material, Appendix A, Lemma A.1 (ii), stated here with the
bound `s ≤ t` in place of the hypothesis on `pre_k(S)`. -/
theorem kmers_getElem?_sub {k : ℕ} {K : Finset (List α)} {w : List (List α)}
    (hw : IsUnitig K w) {S : List α} (hS : ∀ x ∈ kmers k S, x ∈ K) {t i : ℕ} {u : List α}
    (ht : (kmers k S)[t]? = some u) (hi : w[i]? = some u) (s : ℕ) (hst : s ≤ t) (hsi : s ≤ i) :
    (kmers k S)[t - s]? = w[i - s]? :=
  bstar (shape_of_isUnitig hw) (linked_kmers hS) s t i u ht hi hst hsi

/-- **A string meets a unitig through its own ends (Lemma A.2 (iv)).** Let `1 ≤ k`, let `K` be a
finite set of words of length `k`, let `w = (x₀, …, x_m)` be a unitig of `G_basic(K)`, and let `S`
be a string whose `k`-mers lie in `K`, that shares a `k`-mer with `w`, and of which `spell w` is not
a substring. Then `pre_k(S) = xᵢ` for some `1 ≤ i ≤ m`, or `suf_k(S) = xⱼ` for some `0 ≤ j ≤ m - 1`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Supplemental Material, Appendix A, Lemma A.2 (iv), there for an unsafe
unitig and every segment. -/
theorem enters_through_ends {k : ℕ} (hk : 1 ≤ k) {K : Finset (List α)}
    (hK : ∀ x ∈ K, x.length = k) {w : List (List α)} (hw : IsUnitig K w) {S : List α}
    (hS : ∀ x ∈ kmers k S, x ∈ K) (hmeet : ∃ x ∈ w, x ∈ kmers k S) (hno : ¬spell w <:+: S) :
    (∃ i < w.length, 1 ≤ i ∧ w[i]? = some (S.take k)) ∨
      ∃ j < w.length - 1, w[j]? = some (S.drop (S.length - k)) := by
  obtain ⟨x, hxw, hxS⟩ := hmeet
  rcases (not_infix_iff_unsafeCase hk hK hw hS).1 hno with h1 | ⟨-, h⟩ | ⟨-, h⟩ |
      ⟨-, -, i, hil, j, hjl, hi1, -, hi, -⟩
  · exact absurd hxS (h1 x hxw)
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨i, hil, hi1, hi⟩

/-- **An unsafe unitig has an edge (Lemma A.2 (i)).** Let `1 ≤ k`, let `𝒮` be a finite set of
strings and let `w = (x₀, …, x_m)` be a unitig of `G_basic(sp_k(𝒮))` that is unsafe (`IsUnsafe 𝒮
w`). Then `m ≥ 1`: `w` has at least two vertices.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Supplemental Material, Appendix A, Lemma A.2 (i). -/
theorem two_le_length_of_isUnsafe {k : ℕ} (hk : 1 ≤ k) {𝒮 : Finset (List α)}
    {w : List (List α)} (hw : IsUnitig (kmerSet k 𝒮) w) (hu : IsUnsafe 𝒮 w) :
    2 ≤ w.length := by
  by_contra hlt
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil w hw.1.1
  obtain ⟨S, hS, hxS⟩ := mem_kmerSet.1 (hw.1.2.1 x hx)
  rcases (isUnsafe_iff hk hw).1 hu S hS with h1 | ⟨-, i, hil, hi1, -⟩ | ⟨-, j, hjl, -⟩ |
      ⟨-, -, i, hil, -, -, hi1, -⟩
  · exact h1 x hx hxS
  all_goals omega

/-- **Perfect coverage (Corollary 1).** Let `1 ≤ k`, let `X` be a string and let `w = (x₀, …, x_m)`
be a unitig of `G_basic(sp_k(X))` (`IsUnitig (kmerSet k {X}) w`). Then `spell w` is not a substring
of `X` iff either `occ_X(pre_k(X)) = occ_X(suf_k(X)) = 1`, `pre_k(X) = xᵢ` and `suf_k(X) = x_{i-1}`
for some `1 ≤ i ≤ m`, or `occ_X(pre_k(X)) = occ_X(suf_k(X)) = 2`, `pre_k(X) = xᵢ` and `suf_k(X) =
xⱼ` for some `0 < i ≤ j < m`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Corollary 1, and Supplemental Material,
Appendix A. -/
theorem not_infix_iff_perfectCoverage {k : ℕ} (hk : 1 ≤ k) {X : List α} {w : List (List α)}
    (hw : IsUnitig (kmerSet k {X}) w) :
    ¬spell w <:+: X ↔
      (occ X (X.take k) = 1 ∧ occ X (X.drop (X.length - k)) = 1 ∧
        ∃ i < w.length, 1 ≤ i ∧ w[i]? = some (X.take k) ∧
          w[i - 1]? = some (X.drop (X.length - k))) ∨
      (occ X (X.take k) = 2 ∧ occ X (X.drop (X.length - k)) = 2 ∧
        ∃ i < w.length, ∃ j < w.length - 1, 0 < i ∧ i ≤ j ∧ w[i]? = some (X.take k) ∧
          w[j]? = some (X.drop (X.length - k))) := by
  have hS : ∀ x ∈ kmers k X, x ∈ kmerSet k {X} := fun x hx =>
    mem_kmerSet.2 ⟨X, Finset.mem_singleton_self X, hx⟩
  have hall : ∀ x ∈ w, x ∈ kmers k X := fun x hx => by
    obtain ⟨S, hS, hx⟩ := mem_kmerSet.1 (hw.1.2.1 x hx)
    rw [Finset.mem_singleton] at hS
    exact hS ▸ hx
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil w hw.1.1
  have hXk : k ≤ X.length := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (hall x0 hx0)
    rw [getElem?_kmers] at hn
    split_ifs at hn with h
    omega
  rw [not_infix_iff_unsafeCase hk (fun x hx => length_of_mem_kmerSet hx) hw hS]
  unfold UnsafeCase
  have hS' := shape_of_isUnitig hw
  have hg := linked_kmers hS
  have hu := segment_head hXk
  have hv := segment_last hXk
  rw [occ_eq_count (k := k) (by rw [List.length_take]; omega),
    occ_eq_count (k := k) (by rw [List.length_drop]; omega)]
  constructor
  · rintro (h1 | ⟨hc, i, hil, hi1, hi⟩ | ⟨hc, j, hjl, hj⟩ |
      ⟨hcu, hcv, i, hil, j, hjl, hi1, hij, hi, hj⟩)
    · exact absurd (hall x0 hx0) (h1 x0 hx0)
    · obtain ⟨y, hy, hgy, hcy⟩ := start_once hS' hg hall hu hc hi1 hi
      rw [hv] at hgy
      cases hgy
      exact Or.inl ⟨hc, hcy, i, hil, hi1, hi, hy⟩
    · obtain ⟨y, hy, hgy, hcy⟩ := end_once hS' hg hall hv hc (by omega) hj
      rw [hu] at hgy
      cases hgy
      exact Or.inl ⟨hcy, hc, j + 1, lt_of_some hy, by omega, hy, by simpa using hj⟩
    · exact Or.inr ⟨hcu, hcv, i, hil, j, hjl, by omega, hij, hi, hj⟩
  · rintro (⟨hc, -, i, hil, hi1, hi, -⟩ | ⟨hcu, hcv, i, hil, j, hjl, hi1, hij, hi, hj⟩)
    · exact Or.inr (Or.inl ⟨hc, i, hil, hi1, hi⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hcu, hcv, i, hil, j, hjl, by omega, hij, hi, hj⟩))

/-- **Maximal unitig.** A unitig `w` of `G_basic(K)` (`IsUnitig K w`) that is not a proper subwalk
of another unitig: every unitig `w'` of which `w` is a contiguous sublist equals `w`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in directed graphs). -/
def IsMaximalUnitig (K : Finset (List α)) (w : List (List α)) : Prop :=
  IsUnitig K w ∧ ∀ w', IsUnitig K w' → w <:+: w' → w' = w

private theorem forced_of_isUnitig {K : Finset (List α)} {w : List (List α)} (hw : IsUnitig K w)
    {i : ℕ} {a b : List α} (ha : w[i]? = some a) (hb : w[i + 1]? = some b) : Forced K a b :=
  ⟨linked_of_isChain hw.1.2.2 i a b ha hb, hw.2.2.2 i (by have := lt_of_some hb; omega) a ha,
    hw.2.2.1 (i + 1) (lt_of_some hb) (by omega) b hb⟩

/-- **Non-branching paths are unitigs.** A non-branching path `p` of `G_basic(K)`
(`CompactedDeBruijn.IsNonBranching K p`: a nonempty list of pairwise distinct elements of `K`, each
step an edge from a vertex of out-degree `1` to a vertex of in-degree `1`) is a unitig (`IsUnitig K
p`).

Source: derived from the definitions in A. Rahman and P. Medvedev, "Assembler artifacts include
misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome
Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and
unitigs in directed graphs). -/
theorem isUnitig_of_isNonBranching {K : Finset (List α)} {p : List (List α)}
    (hp : IsNonBranching K p) : IsUnitig K p := by
  obtain ⟨hne, hmem, hnd, hch⟩ := hp
  have hl := linked_of_isChain hch
  refine ⟨⟨hne, hmem, hch.imp fun _ _ h => h.1⟩, ?_, ?_, ?_⟩
  · rintro ⟨i, hil, hi0, -, -, hper⟩
    have := hper i hil
    rw [Nat.mod_self] at this
    exact List.nodup_iff_getElem?_ne_getElem?.1 hnd 0 i hi0 hil this.symm
  · intro i hil hi0 x hx
    obtain ⟨a, ha⟩ := exists_some (show i - 1 < p.length by omega)
    exact (hl (i - 1) a x ha (by rw [show i - 1 + 1 = i by omega]; exact hx)).2.2
  · intro i hil x hx
    obtain ⟨b, hb⟩ := exists_some (show i + 1 < p.length by omega)
    exact (hl i x b hx hb).2.1

private theorem nodup_of_isUnitig {K : Finset (List α)}
    (hnc : ∀ p, IsNonBranching K p → ¬IsCircular K p) {w : List (List α)}
    (hw : IsUnitig K w) : w.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro a b hab hbl e
  obtain ⟨u, hu⟩ := exists_some (show a < w.length by omega)
  have hrep := (shape_of_isUnitig hw).2.2 a b u hu (by rw [← e, hu]) hab
  obtain ⟨rfl, hb⟩ := hrep
  apply hnc w.dropLast
  · refine ⟨?_, fun v hv => hw.1.2.1 v (List.mem_of_mem_dropLast hv), ?_, ?_⟩
    · rw [← List.length_pos_iff, List.length_dropLast]
      omega
    · rw [List.nodup_iff_getElem?_ne_getElem?]
      intro a' b' hab' hb' e'
      simp only [List.length_dropLast] at hb'
      rw [List.getElem?_dropLast, List.getElem?_dropLast] at e'
      simp only [show a' < w.length - 1 by omega, show b' < w.length - 1 by omega,
        ↓reduceIte] at e'
      obtain ⟨z, hz⟩ := exists_some (show a' < w.length by omega)
      have := (shape_of_isUnitig hw).2.2 a' b' z hz (by rw [← e', hz]) hab'
      omega
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_dropLast] at hi
      simp only [List.getElem_dropLast]
      exact forced_of_isUnitig hw (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  · obtain ⟨y, hy⟩ := exists_some (show b - 1 < w.length by omega)
    refine ⟨u, ?_, y, ?_, forced_of_isUnitig hw hy
      (by rw [show b - 1 + 1 = b by omega, ← e, hu])⟩
    · rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_dropLast]
      simp only [show 0 < w.length - 1 by omega, ↓reduceIte]
      exact hu
    · rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_dropLast,
        List.length_dropLast]
      simp only [show w.length - 1 - 1 = b - 1 by omega]
      simp only [show b - 1 < w.length - 1 by omega, ↓reduceIte]
      exact hy

private theorem isUnitig_compacted {K : Finset (List α)}
    (hnc : ∀ p, IsNonBranching K p → ¬IsCircular K p) {w : List (List α)}
    (hw : IsMaximalUnitig K w) : CompactedDeBruijn.IsUnitig K w := by
  have hnb : IsNonBranching K w := by
    refine ⟨hw.1.1.1, hw.1.1.2.1, nodup_of_isUnitig hnc hw.1, ?_⟩
    rw [List.isChain_iff_getElem]
    intro i hi
    exact forced_of_isUnitig hw.1 (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  refine ⟨hnb, fun u _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := congrArg List.length
      (hw.2 _ (isUnitig_of_isNonBranching h) (List.suffix_cons u w).isInfix)
    simp at this
  · have := congrArg List.length
      (hw.2 _ (isUnitig_of_isNonBranching h) (List.prefix_append w [u]).isInfix)
    simp at this

/-- **At most one unsafe maximal unitig under perfect coverage (derived).** Let `1 ≤ k` and let `X`
be a string such that `G_basic(sp_k(X))` has no circular unitig: no non-branching path `p`
(`CompactedDeBruijn.IsNonBranching`) is circular (`CompactedDeBruijn.IsCircular`: its last and first
vertices form an edge from a vertex of out-degree `1` to a vertex of in-degree `1`). If `w` and `w'`
are maximal unitigs of `G_basic(sp_k(X))` (`IsMaximalUnitig`) and neither `spell w` nor `spell w'`
is a substring of `X`, then `w = w'`.

Source: derived from A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of
unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022)
1746–1753, doi:10.1101/gr.276601.122, Corollary 1 ("this can hold for at most one unitig"), here for
maximal unitigs of a graph with no circular unitig. -/
theorem eq_of_isMaximalUnitig_of_not_infix {k : ℕ} (hk : 1 ≤ k) {X : List α}
    (hnc : ∀ p, IsNonBranching (kmerSet k {X}) p → ¬IsCircular (kmerSet k {X}) p)
    {w w' : List (List α)} (hw : IsMaximalUnitig (kmerSet k {X}) w)
    (hw' : IsMaximalUnitig (kmerSet k {X}) w') (hu : ¬spell w <:+: X)
    (hu' : ¬spell w' <:+: X) : w = w' := by
  have start : ∀ {v : List (List α)}, IsUnitig (kmerSet k {X}) v → ¬spell v <:+: X →
      ∃ i < v.length, 1 ≤ i ∧ v[i]? = some (X.take k) := by
    intro v hv hnv
    rcases (not_infix_iff_perfectCoverage hk hv).1 hnv with
      ⟨-, -, i, hil, hi1, hi, -⟩ | ⟨-, -, i, hil, -, -, hi0, -, hi, -⟩
    · exact ⟨i, hil, hi1, hi⟩
    · exact ⟨i, hil, hi0, hi⟩
  obtain ⟨i, hil, hi1, hi⟩ := start hw.1 hu
  obtain ⟨i', hil', hi1', hi'⟩ := start hw'.1 hu'
  have hc := isUnitig_compacted hnc hw
  have hc' := isUnitig_compacted hnc hw'
  have h : w[i] = w'[i'] := by
    rw [List.getElem?_eq_getElem hil] at hi
    rw [List.getElem?_eq_getElem hil'] at hi'
    exact (Option.some.inj hi).trans (Option.some.inj hi').symm
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd (hc.isCircular_of_lt hc' hil hil' h hlt) (hnc w hc.1)
  · subst heq
    have e0 : w[0] = w'[0] := by
      simpa using hc.1.getElem_sub hc'.1 hil hil' h i le_rfl le_rfl
    exact hc.eq_of_head hc' (by omega) (by omega) e0
  · exact absurd (hc'.isCircular_of_lt hc hil' hil h.symm hgt) (hnc w' hc'.1)

end Unitigs

section Reads

variable {α : Type*}

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)

/-- **Consecutive overlapping reads.** For read intervals `r = [r₁, r₂)` and `s = [s₁, s₂)` of
genome positions, given as pairs `(r₁, r₂)`, `s` follows `r` when `r₁ ≤ s₁`, `r₂ ≤ s₂` and the two
overlap in at least `k - 1` positions, `s₁ + (k - 1) ≤ r₂`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs: consecutive intervals overlap by at least
`k - 1`). -/
def ReadLink (k : ℕ) (r s : ℕ × ℕ) : Prop :=
  r.1 ≤ s.1 ∧ r.2 ≤ s.2 ∧ s.1 + (k - 1) ≤ r.2

instance (k : ℕ) : DecidableRel (ReadLink k) := fun r s => by
  unfold ReadLink
  infer_instance

/-- **Interval covered by overlapping reads.** For a finite set `R` of read intervals, the interval
`I = [a, b)` is covered when there is a chain `r¹, …, rᵗ` (`t ≥ 1`) of reads of `R`, each following
the previous one (`ReadLink k`), such that `a` is the start of `r¹` and `b` is the end of `rᵗ`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs: sequenced read intervals and sequenced
intervals). -/
def IsCoveredInterval (R : Finset (ℕ × ℕ)) (k : ℕ) (I : ℕ × ℕ) : Prop :=
  ∃ rs : List (ℕ × ℕ), (∀ r ∈ rs, r ∈ R) ∧ rs.IsChain (ReadLink k) ∧
    rs.head?.map Prod.fst = some I.1 ∧ rs.getLast?.map Prod.snd = some I.2

/-- **Sequenced interval.** For a finite set `R` of read intervals, a covered interval `I`
(`IsCoveredInterval R k I`) that is maximal: every covered interval `J` with `J₁ ≤ I₁` and `I₂ ≤ J₂`
equals `I`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs: a sequenced interval is a maximal interval
covered by sequenced read intervals, consecutive ones overlapping by at least `k - 1`). -/
def IsSequencedInterval (R : Finset (ℕ × ℕ)) (k : ℕ) (I : ℕ × ℕ) : Prop :=
  IsCoveredInterval R k I ∧
    ∀ J, IsCoveredInterval R k J → J.1 ≤ I.1 → I.2 ≤ J.2 → J = I

/-- **String of an interval.** For a genome `X` and an interval `I = [I₁, I₂)` of positions, `window
X I = X[I₁, I₂)`: the letters of `X` at positions `I₁ ≤ p < I₂` (only those `p < |X|`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs: the string corresponding to a sequenced
interval). -/
def window (X : List α) (I : ℕ × ℕ) : List α := (X.drop I.1).take (I.2 - I.1)

/-- **Sequenced segments.** For a genome `X` and a finite set `R` of read intervals, the set `𝒮` of
the strings `window X I` of the sequenced intervals `I` (`IsSequencedInterval R k I`).

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs: a set of reads induces a set of sequenced
segments). -/
noncomputable def sequencedSegments [DecidableEq α] (X : List α) (R : Finset (ℕ × ℕ)) (k : ℕ) :
    Finset (List α) :=
  (@Finset.filter _ (IsSequencedInterval R k) (Classical.decPred _)
    (R.image Prod.fst ×ˢ R.image Prod.snd)).image (window X)

private theorem chain_window {k : ℕ} (hk : 1 ≤ k) :
    ∀ (rs : List (ℕ × ℕ)) (a b : ℕ), rs.IsChain (ReadLink k) →
      rs.head?.map Prod.fst = some a → rs.getLast?.map Prod.snd = some b →
      ∀ p, a ≤ p → p + k ≤ b → ∃ r ∈ rs, r.1 ≤ p ∧ p + k ≤ r.2
  | [], _, _, _, h, _ => by simp at h
  | [r], a, b, _, ha, hb => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq, List.getLast?_singleton]
      at ha hb
    intro p hp hpb
    exact ⟨r, List.mem_singleton_self r, by omega, by omega⟩
  | r :: s :: rest, a, b, hch, ha, hb => by
    intro p hp hpb
    obtain ⟨hrs, hch'⟩ := List.isChain_cons_cons.1 hch
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at ha
    by_cases h : p + k ≤ r.2
    · exact ⟨r, List.mem_cons_self .., by omega, h⟩
    · have hb' : (s :: rest).getLast?.map Prod.snd = some b := by
        rwa [List.getLast?_cons_cons] at hb
      obtain ⟨t, ht, h1, h2⟩ := chain_window hk (s :: rest) s.1 b hch' (by simp) hb' p
        (by obtain ⟨-, -, h3⟩ := hrs; omega) hpb
      exact ⟨t, List.mem_cons_of_mem _ ht, h1, h2⟩

private theorem take_drop_take (X : List α) (a L n k : ℕ) (h : n + k ≤ L) :
    (((X.drop a).take L).drop n).take k = (X.drop (a + n)).take k := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

/-- **Every `k`-window of a covered interval lies in one read.** Let `1 ≤ k`, let `R` be a finite
set of read intervals and let `I = [I₁, I₂)` be covered (`IsCoveredInterval R k I`). For every
position `p` with `I₁ ≤ p` and `p + k ≤ I₂`, some read `r ∈ R` contains the window `[p, p + k)`: `r₁
≤ p` and `p + k ≤ r₂`.

Source: derived from A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of
unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022)
1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs: consecutive read intervals overlap
by at least `k - 1`). -/
theorem IsCoveredInterval.exists_read {R : Finset (ℕ × ℕ)} {k : ℕ} (hk : 1 ≤ k) {I : ℕ × ℕ}
    (h : IsCoveredInterval R k I) {p : ℕ} (hp : I.1 ≤ p) (hpk : p + k ≤ I.2) :
    ∃ r ∈ R, r.1 ≤ p ∧ p + k ≤ r.2 := by
  obtain ⟨rs, hR, hch, ha, hb⟩ := h
  obtain ⟨r, hr, h1, h2⟩ := chain_window hk rs I.1 I.2 hch ha hb p hp hpk
  exact ⟨r, hR r hr, h1, h2⟩

private theorem mem_kmers_window {k : ℕ} (hk : 1 ≤ k) {X : List α} {I : ℕ × ℕ}
    (hI : I.2 ≤ X.length) {x : List α} : x ∈ kmers k (window X I) ↔
      ∃ p, I.1 ≤ p ∧ p + k ≤ I.2 ∧ x = (X.drop p).take k := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨n, hn⟩
    rw [getElem?_kmers] at hn
    split_ifs at hn with h
    cases hn
    simp only [window, List.length_take, List.length_drop] at h
    refine ⟨I.1 + n, by omega, by omega, ?_⟩
    exact take_drop_take X I.1 _ n k (by omega)
  · rintro ⟨p, hp1, hp2, rfl⟩
    refine ⟨p - I.1, ?_⟩
    rw [getElem?_kmers]
    have hl : (window X I).length = I.2 - I.1 := by simp [window]; omega
    rw [hl]
    simp only [show p - I.1 + k ≤ I.2 - I.1 by omega, ↓reduceIte]
    unfold window
    rw [take_drop_take X I.1 _ (p - I.1) k (by omega), show I.1 + (p - I.1) = p by omega]

-- The ends of a covered interval are a start and an end of reads.
theorem IsCoveredInterval.mem_images {R : Finset (ℕ × ℕ)} {k : ℕ} {I : ℕ × ℕ}
    (h : IsCoveredInterval R k I) : I.1 ∈ R.image Prod.fst ∧ I.2 ∈ R.image Prod.snd := by
  obtain ⟨rs, hR, -, ha, hb⟩ := h
  obtain ⟨r, hr, hr1⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨s, hs, hs2⟩ := Option.map_eq_some_iff.1 hb
  exact ⟨Finset.mem_image.2 ⟨r, hR r (List.mem_of_mem_head? hr), hr1⟩,
    Finset.mem_image.2 ⟨s, hR s (List.mem_of_mem_getLast? hs), hs2⟩⟩

-- Membership in the sequenced segments.
theorem mem_sequencedSegments [DecidableEq α] {X : List α} {R : Finset (ℕ × ℕ)} {k : ℕ}
    {S : List α} :
    S ∈ sequencedSegments X R k ↔ ∃ I, IsSequencedInterval R k I ∧ window X I = S := by
  classical
  unfold sequencedSegments
  rw [Finset.mem_image]
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨I, ⟨-, hI⟩, rfl⟩
    exact ⟨I, hI, rfl⟩
  · rintro ⟨I, hI, rfl⟩
    exact ⟨I, ⟨IsCoveredInterval.mem_images hI.1, hI⟩, rfl⟩

private theorem exists_sequenced {R : Finset (ℕ × ℕ)} {k : ℕ}
    (hR : ∀ r ∈ R, r.1 ≤ r.2) {r : ℕ × ℕ} (hr : r ∈ R) :
    ∃ I, IsSequencedInterval R k I ∧ I.1 ≤ r.1 ∧ r.2 ≤ I.2 := by
  classical
  set C := (R.image Prod.fst ×ˢ R.image Prod.snd).filter
    fun J => IsCoveredInterval R k J ∧ J.1 ≤ r.1 ∧ r.2 ≤ J.2
  have hrC : r ∈ C := by
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hr,
      Finset.mem_image_of_mem _ hr⟩, ⟨[r], fun s hs => ?_, List.isChain_singleton r, rfl, rfl⟩,
      le_rfl, le_rfl⟩
    rw [List.mem_singleton] at hs
    exact hs ▸ hr
  obtain ⟨I, hIC, hmax⟩ := C.exists_max_image (fun J => J.2 - J.1) ⟨r, hrC⟩
  obtain ⟨-, hIc, hI1, hI2⟩ := Finset.mem_filter.1 hIC
  have hrr := hR r hr
  refine ⟨I, ⟨hIc, fun J hJ h1 h2 => ?_⟩, hI1, hI2⟩
  have hJC : J ∈ C := Finset.mem_filter.2
    ⟨Finset.mem_product.2 (IsCoveredInterval.mem_images hJ), hJ, by omega, by omega⟩
  have := hmax J hJC
  ext <;> omega

/-- **The sequenced segments keep the `k`-mers of the reads.** Let `1 ≤ k`, let `X` be a genome and
let `R` be a finite set of read intervals `[r₁, r₂)` with `r₁ ≤ r₂ ≤ |X|`. Then the `k`-mers of the
sequenced segments are those of the reads: `kmerSet k (sequencedSegments X R k) = kmerSet k (R.image
(window X))`, so both define the same de Bruijn graph.

Source: derived from A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of
unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022)
1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs: the read set that induced the
segments is irrelevant). -/
theorem kmerSet_sequencedSegments {k : ℕ} (hk : 1 ≤ k) [DecidableEq α] {X : List α}
    {R : Finset (ℕ × ℕ)} (hR : ∀ r ∈ R, r.1 ≤ r.2 ∧ r.2 ≤ X.length) :
    kmerSet k (sequencedSegments X R k) = kmerSet k (R.image (window X)) := by
  ext x
  simp only [mem_kmerSet, mem_sequencedSegments, Finset.mem_image]
  constructor
  · rintro ⟨S, ⟨I, hI, rfl⟩, hx⟩
    obtain ⟨rs, hrs, hch, ha, hb⟩ := hI.1
    have hIX : I.2 ≤ X.length := by
      obtain ⟨s, hs, hs2⟩ := Option.map_eq_some_iff.1 hb
      have := hR s (hrs s (List.mem_of_mem_getLast? hs))
      omega
    obtain ⟨p, hp1, hp2, rfl⟩ := (mem_kmers_window hk hIX).1 hx
    obtain ⟨r, hr, h1, h2⟩ := chain_window hk rs I.1 I.2 hch ha hb p hp1 hp2
    exact ⟨window X r, ⟨r, hrs r hr, rfl⟩,
      (mem_kmers_window hk (hR r (hrs r hr)).2).2 ⟨p, h1, h2, rfl⟩⟩
  · rintro ⟨S, ⟨r, hr, rfl⟩, hx⟩
    obtain ⟨I, hI, h1, h2⟩ := exists_sequenced (k := k) (fun r hr => (hR r hr).1) hr
    obtain ⟨p, hp1, hp2, rfl⟩ := (mem_kmers_window hk (hR r hr).2).1 hx
    have hIX : I.2 ≤ X.length := by
      obtain ⟨rs, hrs, -, -, hb⟩ := hI.1
      obtain ⟨s, hs, hs2⟩ := Option.map_eq_some_iff.1 hb
      have := hR s (hrs s (List.mem_of_mem_getLast? hs))
      omega
    exact ⟨window X I, ⟨I, hI, rfl⟩, (mem_kmers_window hk hIX).2 ⟨p, by omega, by omega, rfl⟩⟩

/-- **Theorem 1 for the sequenced segments of error-free reads.** Let `1 ≤ k`, let `X` be a genome,
let `R` be a finite set of read intervals `[r₁, r₂)` with `r₁ ≤ r₂ ≤ |X|`, and let `w` be a unitig
of the de Bruijn graph of the read `k`-mers, `G_basic(kmerSet k (R.image (window X)))`. Then `w` is
unsafe for the sequenced segments `𝒮 = sequencedSegments X R k` iff every `S ∈ 𝒮` satisfies one of
the four cases `UnsafeCase k w S`.

Source: A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe
unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753,
doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Theorem 1. -/
theorem isUnsafe_sequencedSegments_iff {k : ℕ} (hk : 1 ≤ k) [DecidableEq α] {X : List α}
    {R : Finset (ℕ × ℕ)} (hR : ∀ r ∈ R, r.1 ≤ r.2 ∧ r.2 ≤ X.length) {w : List (List α)}
    (hw : IsUnitig (kmerSet k (R.image (window X))) w) :
    IsUnsafe (sequencedSegments X R k) w ↔ ∀ S ∈ sequencedSegments X R k, UnsafeCase k w S :=
  isUnsafe_iff hk (by rwa [kmerSet_sequencedSegments hk hR])

end Reads

end Cslib.Bioinformatics.Assembly.UnsafeUnitigs
