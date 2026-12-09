/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasNumeration
import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Combinatorics.Words.DumontThomasRightNumeration

/-!
# Dumont–Thomas numeration on a left-periodic word

The depth is the first multiple of the period whose iterated seed has enough letters. The
proper-prefix expansion at that depth has a first block strictly before the final scaled copy
of the seed. Conversely, that cutoff characterizes the possible depth and gives uniqueness.

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, Theorem 4.2.
-/

open Filter

namespace MetaMathlibExt
namespace dumontThomasLeftNumerationProof

private def block {A : Type*} (v : ℕ → A) (m : ℕ) : List A :=
  (List.range m).reverse.map v

private def span {A : Type*} (η : A → List A) (b : A) (k : ℕ) : ℕ :=
  (morphIterate η k [b]).length

private theorem block_length {A : Type*} (v : ℕ → A) (m : ℕ) : (block v m).length = m := by
  simp [block]

private theorem block_getElem {A : Type*} (v : ℕ → A) {m i : ℕ}
    (hi : i < (block v m).length) : (block v m)[i] = v (m - 1 - i) := by
  simp only [block, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]

-- A left-periodic word is read from the end; reversing the range restores ordinary list order.
private theorem periodic_image {A : Type*} (η : A → List A) (v : ℕ → A) (p : ℕ)
    (hper : ∀ m i (hi : i < (morphIterate η p (block v m)).length),
      (morphIterate η p (block v m))[(morphIterate η p (block v m)).length - 1 - i]'(by omega) =
        v i)
    (m : ℕ) : morphIterate η p (block v m) =
      block v (morphIterate η p (block v m)).length := by
  let l := morphIterate η p (block v m)
  change l = block v l.length
  apply List.ext_getElem
  · simp only [block_length]
  · intro j hj hj'
    rw [block_getElem]
    have e := hper m (l.length - 1 - j) (by change l.length - 1 - j < l.length; omega)
    have he : l.length - 1 - (l.length - 1 - j) = j := by omega
    change l[l.length - 1 - (l.length - 1 - j)]'(by omega) = v (l.length - 1 - j) at e
    simpa only [he] using e

private theorem seed_is_block {A : Type*} (η : A → List A) (b : A) (v : ℕ → A)
    (hv₀ : v 0 = b) (p : ℕ)
    (hper : ∀ m i (hi : i < (morphIterate η p (block v m)).length),
      (morphIterate η p (block v m))[(morphIterate η p (block v m)).length - 1 - i]'(by omega) =
        v i)
    (j : ℕ) : morphIterate η (p * j) [b] = block v (span η b (p * j)) := by
  induction j with
  | zero => simp [span, block, morphIterate_zero, hv₀]
  | succ j ih =>
      change morphIterate η (p * (j + 1)) [b] =
        block v (morphIterate η (p * (j + 1)) [b]).length
      simp only [Nat.mul_succ, morphIterate_add]
      rw [ih]
      exact periodic_image η v p hper _

private theorem seed_last {A : Type*} (η : A → List A) (hη : IsNonErasing η) (b : A)
    (v : ℕ → A) (hv₀ : v 0 = b) (p : ℕ)
    (hper : ∀ m i (hi : i < (morphIterate η p (block v m)).length),
      (morphIterate η p (block v m))[(morphIterate η p (block v m)).length - 1 - i]'(by omega) =
        v i) :
    (morphIterate η p [b]).getLast? = some b := by
  have he := seed_is_block η b v hv₀ p hper 1
  rw [Nat.mul_one] at he
  have hpos : 0 < span η b p :=
    List.length_pos_iff.mpr (morphIterate_singleton_ne_nil hη p b)
  rw [he, List.getLast?_eq_getElem?]
  refine List.getElem?_eq_some_iff.mpr ⟨?_, ?_⟩
  · simpa only [block_length] using (Nat.sub_lt hpos (show 0 < (1 : ℕ) by decide))
  · rw [block_getElem, block_length, Nat.sub_self, hv₀]

private theorem span_mono {A : Type*} (η : A → List A) (hη : IsNonErasing η) (b : A) :
    Monotone (span η b) := by
  have hl (j : ℕ) (w : List A) : w.length ≤ (morphIterate η j w).length := by
    induction w with
    | nil => simp
    | cons a w hw =>
        change ([a] ++ w).length ≤ (morphIterate η j ([a] ++ w)).length
        rw [morphIterate_append, List.length_append, List.length_append, List.length_singleton]
        exact Nat.add_le_add (List.length_pos_iff.mpr (morphIterate_singleton_ne_nil hη j a)) hw
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  simpa only [span, morphIterate_add] using hl d (morphIterate η i [b])

private theorem block_prefix {A : Type*} (v : ℕ → A) (l n : ℕ) :
    (List.range (l - n)).map (fun t => v (l - 1 - t)) <+: block v l := by
  have h : List.take (l - n) (block v l) =
      (List.range (l - n)).map (fun t => v (l - 1 - t)) := by
    apply List.ext_getElem
    · simp [block_length]
    · intro i hi hj
      rw [List.getElem_take, block_getElem, List.getElem_map, List.getElem_range]
  exact h ▸ List.take_prefix _ _

-- The numerical cutoff selects one multiple of the period, without choosing any letters.
private theorem exists_threshold {A : Type*} (η : A → List A) (hη : IsNonErasing η) (b : A)
    (hgrow : Tendsto (fun k => (morphIterate η k [b]).length) atTop atTop)
    {p N : ℕ} (hp : 0 < p) (hN : 2 ≤ N) :
    ∃ j : ℕ, 0 < j ∧ N ≤ span η b (p * j) ∧ span η b (p * j - p) < N := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_atTop.1 hgrow) N)
  have he : ∃ j : ℕ, N ≤ span η b (p * j) := by
    refine ⟨k, (hk k le_rfl).trans (span_mono η hη b ?_)⟩
    simpa using Nat.mul_le_mul_right k hp
  let j := Nat.find he
  have hj : N ≤ span η b (p * j) := Nat.find_spec he
  have hj₀ : 0 < j := by
    by_contra! hn
    have hz : j = 0 := by omega
    simp only [hz, mul_zero, span, morphIterate_zero, List.length_singleton] at hj
    omega
  refine ⟨j, hj₀, hj, ?_⟩
  have heq : p * j - p = p * (j - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [heq]
  exact lt_of_not_ge (Nat.find_min he (by change j - 1 < j; omega))

private def expansion {A : Type*} (η : A → List A) (k : ℕ) (s : ℕ → List A × A) : List A :=
  ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten

private def firstBlock {A : Type*} (η : A → List A) (k p : ℕ) (s : ℕ → List A × A) : List A :=
  ((List.range p).map fun t => morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten

private theorem expansion_length {A : Type*} (η : A → List A) (k : ℕ) (s : ℕ → List A × A) :
    (expansion η k s).length = ∑ j ∈ Finset.range k, (morphIterate η j (s j).1).length := by
  rw [expansion, List.length_flatten, List.map_map, List.map_reverse, List.sum_reverse_nat,
    ← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext j
  simp

private theorem shifted_block {A : Type*} (η : A → List A) {k p : ℕ} (hpk : p ≤ k)
    (s : ℕ → List A × A) : expansion η p (fun j => s (j + (k - p))) = firstBlock η k p s := by
  have e : (List.range p).reverse.map
      (fun j => morphIterate η j (s (j + (k - p))).1) =
      (List.range p).map (fun i => morphIterate η (p - 1 - i) (s (k - 1 - i)).1) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      have hi' : i < p := by simpa using hj
      rw [show p - 1 - i + (k - p) = k - 1 - i by omega]
  exact congrArg List.flatten e

private theorem iterate_flatten {A : Type*} (η : A → List A) (n : ℕ) (ws : List (List A)) :
    morphIterate η n ws.flatten = (ws.map (morphIterate η n)).flatten := by
  induction ws with
  | nil =>
      induction n with
      | zero => rfl
      | succ n ih =>
          change morphIterate η n [] = [] at ih
          change morphIterate η (n + 1) [] = []
          rw [morphIterate_succ, ih, morphExtend_nil]
  | cons w ws ih => simp only [List.flatten_cons, List.map_cons, morphIterate_append, ih]

private theorem expansion_split {A : Type*} (η : A → List A) {k p : ℕ} (hpk : p ≤ k)
    (s : ℕ → List A × A) :
    expansion η k s = morphIterate η (k - p) (firstBlock η k p s) ++ expansion η (k - p) s := by
  let n := k - p
  have he : ((fun j => morphIterate η j (s j).1) ∘ (fun j => n + j)) =
      morphIterate η n ∘ (fun j => morphIterate η j (s (j + n)).1) := by
    funext j
    change morphIterate η (n + j) (s (n + j)).1 =
      morphIterate η n (morphIterate η j (s (j + n)).1)
    rw [Nat.add_comm n j, morphIterate_add]
  have h : expansion η (n + p) s =
      morphIterate η n (expansion η p (fun j => s (j + n))) ++ expansion η n s := by
    simp only [expansion, List.range_add, List.reverse_append, List.map_append,
      List.flatten_append, List.map_reverse, iterate_flatten, List.map_map, he]
  rw [show n + p = k from Nat.sub_add_cancel hpk, shifted_block η hpk s] at h
  exact h

private theorem firstBlock_prefix {A : Type*} (η : A → List A) {p k : ℕ}
    (hp : 0 < p) (hpk : p ≤ k) {b : A} {s : ℕ → List A × A}
    (hs : IsLetterAdmissibleSequence η b s (k - 1)) :
    firstBlock η k p s ++ [(s (k - p)).2] <+: morphIterate η p [b] := by
  have h : IsLetterAdmissibleSequence η b (fun j => s (j + (k - p))) (p - 1) := by
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa only [Nat.add_right_comm i 1 (k - p)] using hs.1 (i + (k - p)) (by omega)
    · simpa only [show p - 1 + (k - p) = k - 1 by omega] using hs.2
  have he : expansion η p (fun j => s (j + (k - p))) ++ [(s (k - p)).2] <+:
      morphIterate η p [b] := by
    simpa only [expansion, Nat.zero_add, Nat.sub_add_cancel hp] using
      h.expansion_prefix η (fun j => s (j + (k - p))) (p - 1) b
  rwa [shifted_block η hpk s] at he

private theorem remaining_expansion_lt {A : Type*} (η : A → List A) {k p : ℕ}
    (hp : 0 < p) {b : A} {s : ℕ → List A × A}
    (hs : IsLetterAdmissibleSequence η b s (k - 1)) :
    (expansion η (k - p) s).length < span η (s (k - p)).2 (k - p) := by
  by_cases h₀ : k - p = 0
  · simp [h₀, expansion, span, morphIterate_zero]
  have hpos : 0 < k - p := Nat.pos_of_ne_zero h₀
  have h : IsLetterAdmissibleSequence η (s (k - p)).2 s (k - p - 1) := by
    refine ⟨fun i hi => hs.1 i (by omega), ?_⟩
    have e := hs.1 (k - p - 1) (by omega)
    rwa [Nat.sub_add_cancel hpos] at e
  have hprefix : expansion η (k - p) s ++ [(s 0).2] <+:
      morphIterate η (k - p) [(s (k - p)).2] := by
    simpa only [expansion, Nat.sub_add_cancel hpos] using
      h.expansion_prefix η s (k - p - 1) (s (k - p)).2
  simpa only [span, List.length_append, List.length_singleton, Nat.succ_le_iff] using
    hprefix.length_le

-- A shortened first block lies strictly before the final copy of the left seed.
private theorem cutoff_iff {A : Type*} (η : A → List A) (b : A) {k p : ℕ}
    (hp : 0 < p) (hpk : p ≤ k) (hlast : (morphIterate η p [b]).getLast? = some b)
    {s : ℕ → List A × A} (hs : IsLetterAdmissibleSequence η b s (k - 1)) :
    firstBlock η k p s ++ [(s (k - p)).2] ≠ morphIterate η p [b] ↔
      (expansion η k s).length + span η b (k - p) < span η b k := by
  let q := k - p
  let top := firstBlock η k p s
  let c := (s q).2
  have hsplit : expansion η k s = morphIterate η q top ++ expansion η q s :=
    expansion_split η hpk s
  have hscale : morphIterate η k [b] = morphIterate η q (morphIterate η p [b]) := by
    rw [show k = p + q by omega, morphIterate_add]
  change top ++ [c] ≠ morphIterate η p [b] ↔ (expansion η k s).length + span η b q < span η b k
  constructor
  · intro hne
    obtain ⟨t, ht⟩ : top ++ [c] <+: morphIterate η p [b] := firstBlock_prefix η hp hpk hs
    have htne : t ≠ [] := by
      intro h
      exact hne (by simpa only [h, List.append_nil] using ht)
    have hlast' := hlast
    rw [← ht, List.getLast?_append] at hlast'
    cases e : t.getLast? with
    | none => exact (htne (List.getLast?_eq_none_iff.mp e)).elim
    | some z =>
        rw [e] at hlast'
        have hz : z = b := Option.some.inj hlast'
        subst z
        obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.mp e
        have ht' : span η b q ≤ (morphIterate η q t).length := by
          rw [hw, morphIterate_append, List.length_append, span]
          omega
        have hl : (expansion η q s).length < (morphIterate η q [c]).length :=
          remaining_expansion_lt η hp hs
        change (expansion η k s).length + (morphIterate η q [b]).length <
          (morphIterate η k [b]).length
        rw [hscale, ← ht, morphIterate_append, morphIterate_append, List.length_append,
          List.length_append, hsplit, List.length_append]
        change span η b q ≤ (morphIterate η q t).length at ht'
        unfold span at ht'
        omega
  · intro hl he
    have hc : c = b := by
      rw [← he, List.getLast?_append] at hlast
      simpa using hlast
    change (expansion η k s).length + (morphIterate η q [b]).length <
      (morphIterate η k [b]).length at hl
    rw [hscale, ← he, morphIterate_append, List.length_append, hsplit,
      List.length_append, hc] at hl
    omega

private theorem depth_gap {p k l : ℕ} (hp : 0 < p) (hk : p ∣ k) (hl : p ∣ l)
    (hlt : l < k) : l ≤ k - p := by
  obtain ⟨i, rfl⟩ := hk
  obtain ⟨j, rfl⟩ := hl
  have hji : j < i := (Nat.mul_lt_mul_left hp).mp hlt
  have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hji)
  rw [Nat.mul_succ] at h
  omega

end dumontThomasLeftNumerationProof

open dumontThomasLeftNumerationProof in
/-- **Dumont–Thomas numeration for left-infinite periodic points.** Let $\eta$ be a
substitution on an alphabet $A$, let $b \in A$ be a growing letter, i.e.
$|\eta^k(b)| \to \infty$, and let $\cdots u_{-2} u_{-1}$ be a left-infinite word over $A$ with
$u_{-1} = b$. Let $p \ge 1$ be such that for every $m$ the word $\eta^p(u_{-m} \cdots u_{-1})$
is a suffix of $\cdots u_{-2} u_{-1}$. Then for every integer $N \ge 2$ there are a natural
number $k$ and a $b$-admissible sequence $(m_i, a_i)_{0 \le i \le k-1}$ of pairs of a finite
word and a letter such that $p$ divides $k$, $N \le |\eta^k(b)|$,
$\eta^{p-1}(m_{k-1}) \cdots \eta^0(m_{k-p})\, a_{k-p} \ne \eta^p(b)$ and
$u_{-|\eta^k(b)|} \cdots u_{-N-1} = \eta^{k-1}(m_{k-1}) \cdots \eta^0(m_0)$. Moreover, if $k'$
and a $b$-admissible sequence $(m'_i, a'_i)_{0 \le i \le k'-1}$ have the same properties, then
$k' = k$ and $(m'_i, a'_i) = (m_i, a_i)$ for every $i < k$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Theorem 4.2. -/
public theorem dumontThomas_numeration_leftPeriodic {A : Type*} (η : A → List A)
    (hη : IsSubstitution η) (b : A)
    (hgrow : Filter.Tendsto (fun k => (morphIterate η k [b]).length) Filter.atTop
      Filter.atTop)
    (v : ℕ → A) (hv₀ : v 0 = b) (p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ m i (hi : i < (morphIterate η p ((List.range m).reverse.map v)).length),
      (morphIterate η p ((List.range m).reverse.map v))[(morphIterate η p
        ((List.range m).reverse.map v)).length - 1 - i]'(by omega) = v i)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ k s, (p ∣ k ∧ N ≤ (morphIterate η k [b]).length ∧
        IsLetterAdmissibleSequence η b s (k - 1) ∧
        ((List.range p).map fun t => morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++
          [(s (k - p)).2] ≠ morphIterate η p [b] ∧
        (List.range ((morphIterate η k [b]).length - N)).map
            (fun t => v ((morphIterate η k [b]).length - 1 - t)) =
          ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten) ∧
      ∀ k' s', (p ∣ k' ∧ N ≤ (morphIterate η k' [b]).length ∧
        IsLetterAdmissibleSequence η b s' (k' - 1) ∧
        ((List.range p).map fun t => morphIterate η (p - 1 - t) (s' (k' - 1 - t)).1).flatten ++
          [(s' (k' - p)).2] ≠ morphIterate η p [b] ∧
        (List.range ((morphIterate η k' [b]).length - N)).map
            (fun t => v ((morphIterate η k' [b]).length - 1 - t)) =
          ((List.range k').reverse.map fun j => morphIterate η j (s' j).1).flatten) →
        k' = k ∧ ∀ i < k, s' i = s i := by
  have hp₀ : 0 < p := hp
  have hne := hη.isNonErasing
  have hlast := seed_last η hne b v hv₀ p hper
  obtain ⟨j, hj, hjN, hjprev⟩ := exists_threshold η hne b hgrow hp₀ hN
  let k := p * j
  have hk : p ∣ k := ⟨j, rfl⟩
  have hpk : p ≤ k := by
    simpa only [k, Nat.mul_one] using Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr hj)
  have hkpos : 0 < k := hp₀.trans_le hpk
  have hNle : N ≤ span η b k := hjN
  have hbefore : span η b (k - p) < N := hjprev
  let m := (List.range (span η b k - N)).map (fun t => v (span η b k - 1 - t))
  have hm : m <+: morphIterate η k [b] := by
    rw [show morphIterate η k [b] = block v (span η b k) from
      seed_is_block η b v hv₀ p hper j]
    exact block_prefix v (span η b k) N
  have hmLen : m.length = span η b k - N := by simp [m]
  have hmLt : m.length < (morphIterate η k [b]).length := by
    change m.length < span η b k
    rw [hmLen]
    omega
  obtain ⟨s, ⟨hs, _⟩, huniq, hword⟩ :=
    existsUnique_letterAdmissibleSequence_of_properPrefix η hη k hkpos m b hm hmLt
  change m = expansion η k s at hword
  have hlen : (expansion η k s).length = span η b k - N := by rw [← hword, hmLen]
  have hcut := (cutoff_iff η b hp₀ hpk hlast hs).mpr (by rw [hlen]; omega)
  refine ⟨k, s, ⟨hk, hNle, hs, hcut, hword⟩, ?_⟩
  intro k' s' ⟨hk', hNle', hs', hcut', hword'⟩
  change N ≤ span η b k' at hNle'
  have hkpos' : 0 < k' := by
    by_contra! h
    have h0 : k' = 0 := by omega
    simp only [h0, span, morphIterate_zero, List.length_singleton] at hNle'
    omega
  have hpk' : p ≤ k' := Nat.le_of_dvd hkpos' hk'
  have hbefore' : span η b (k' - p) < N := by
    have h := (cutoff_iff η b hp₀ hpk' hlast hs').mp hcut'
    have he : (expansion η k' s').length = span η b k' - N := by
      simpa only [span, expansion, List.length_map, List.length_range] using
        (congrArg List.length hword').symm
    rw [he] at h
    omega
  have heq : k' = k := by
    rcases lt_trichotomy k' k with h | h | h
    · have hb := span_mono η hne b (depth_gap hp₀ hk hk' h)
      omega
    · exact h
    · have hb := span_mono η hne b (depth_gap hp₀ hk' hk h)
      omega
  subst k'
  refine ⟨rfl, huniq s' hs' ?_⟩
  change m = expansion η k s' at hword'
  rw [← expansion_length]
  exact congrArg List.length hword'

end MetaMathlibExt
