/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.NColorCompositionProhibitedRecurrence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Subsequences of the counts of compositions with prohibited colors

We follow Hopkins and Wang, *Allowing or Prohibiting Two Consecutive Colors in n-Color
Compositions*, Journal of Integer Sequences 27 (2024), Article 24.7.8, Theorem 14, pp. 14–15.
https://cs.uwaterloo.ca/journals/JIS/VOL27/Hopkins/hopkins8.pdf

For compositions avoiding color `2`, either the leading part can be shortened, or its
size equals its color. In the latter case a leading `1` leaves a tail of size `n + 1`
in a composition of size `n + 2`; a leading color at least `3` leaves a tail of size
less than `n`. Differencing this count gives the order-three recurrence. The trisection
of the count avoiding colors `1` and `2` and the bisection of the count avoiding just `2`
then satisfy the same recurrence with the same initial values.

The bounded-list encoding and leading-part decomposition adapt the arguments in
`NColorCompositionProhibitedRecurrence` to natural sizes and one prohibited color.
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-- **n-color compositions without color 2.** For a natural number $n$, $\mathrm{CCo}_{\hat 2}(n)$
is the set of $n$-color compositions of $n$ in which no part has color $2$: finite sequences of
pairs $(k_1, c_1), \dots, (k_m, c_m)$ of natural numbers (part $k_i$ with color $c_i$) such that
$1 \le c_i \le k_i$ and $c_i \ne 2$ for every $i$, and $k_1 + \dots + k_m = n$. -/
@[expose] public def ColorCompProhibit2 (n : ℕ) : Type :=
  { l : List (ℕ × ℕ) //
    (∀ pc ∈ l, 1 ≤ pc.2 ∧ pc.2 ≤ pc.1 ∧ pc.2 ≠ 2) ∧
      (l.map Prod.fst).sum = n }

/-- **Count of n-color compositions avoiding color 2.** An $n$-color composition of a natural
number $n$ is a finite sequence of parts, each a positive integer $k$ carrying a color $c$ with
$1 \le c \le k$, whose sizes sum to $n$. For a natural number $n$, $\operatorname{cco}_{\hat 2}(n)$
is the number of $n$-color compositions of $n$ in which no part has color $2$. -/
@[expose] public noncomputable def ccoProhibit2 (n : ℕ) : ℕ :=
  Nat.card (ColorCompProhibit2 n)

private theorem prohibit2_finite (n : ℕ) : Finite (ColorCompProhibit2 n) := by
  let α := Fin (n + 1) × Fin (n + 1)
  let code (p : ColorCompProhibit2 n) : Σ m : Fin (n + 1), Fin (m : ℕ) → α := by
    have hlen := List.length_le_sum_of_one_le (p.val.map Prod.fst) (by
      intro k hk
      obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hk
      exact (p.property.1 pc hpc).1.trans (p.property.1 pc hpc).2.1)
    rw [List.length_map] at hlen
    have hs := p.property.2
    refine ⟨⟨p.val.length, by omega⟩, fun i => ?_⟩
    have hi := List.getElem_mem (l := p.val) i.isLt
    have hc := (p.property.1 _ hi).2.1
    have hk := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) hi)
    exact (⟨p.val[i.val].1, by omega⟩, ⟨p.val[i.val].2, by omega⟩)
  refine Finite.of_injective code fun p q h => Subtype.ext ?_
  let decode (s : Σ m : Fin (n + 1), Fin (m : ℕ) → α) : List (ℕ × ℕ) :=
    List.ofFn fun i => ((s.2 i).1.val, (s.2 i).2.val)
  simpa only [decode, code, Prod.eta, List.ofFn_getElem] using congrArg decode h

private abbrev HeadCases (n : ℕ) :=
  ColorCompProhibit2 (n + 1) ⊕ (ColorCompProhibit2 (n + 1) ⊕
    (Σ i : Fin n, ColorCompProhibit2 i))

private def cutHead₂ {n : ℕ} : ColorCompProhibit2 (n + 2) → HeadCases n
  | ⟨[], h⟩ => False.elim (by simp at h)
  | ⟨(k, c) :: l, h⟩ => by
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at h
    obtain ⟨⟨⟨hc, hck, hc₂⟩, hl⟩, hs⟩ := h
    if hkc : k = c then
      if hc₁ : c = 1 then
        exact .inr (.inl ⟨l, hl, by omega⟩)
      else
        let i : Fin n := ⟨n + 2 - c, by omega⟩
        exact .inr (.inr ⟨i, ⟨l, hl, by change _ = n + 2 - c; omega⟩⟩)
    else
      exact .inl ⟨(k - 1, c) :: l, by
        simp only [List.forall_mem_cons, List.map_cons, List.sum_cons]
        exact ⟨⟨⟨hc, by omega, hc₂⟩, hl⟩, by omega⟩⟩

private def restoreHead₂ {n : ℕ} : HeadCases n → ColorCompProhibit2 (n + 2)
  | .inl ⟨[], h⟩ => False.elim (by simp at h)
  | .inl ⟨(k, c) :: l, h⟩ => ⟨(k + 1, c) :: l, by
      simp only [List.forall_mem_cons, List.map_cons, List.sum_cons] at h ⊢
      obtain ⟨⟨⟨hc, hck, hc₂⟩, hl⟩, hs⟩ := h
      exact ⟨⟨⟨hc, by omega, hc₂⟩, hl⟩, by omega⟩⟩
  | .inr (.inl ⟨l, hl, hs⟩) => ⟨(1, 1) :: l, by
      simp only [List.forall_mem_cons, List.map_cons, List.sum_cons]
      exact ⟨⟨by decide, hl⟩, by omega⟩⟩
  | .inr (.inr ⟨i, ⟨l, hl, hs⟩⟩) =>
    let c := n + 2 - i.val
    ⟨(c, c) :: l, by
      have hi := i.isLt
      simp only [List.forall_mem_cons, List.map_cons, List.sum_cons]
      exact ⟨⟨⟨by dsimp [c]; omega, le_rfl, by dsimp [c]; omega⟩, hl⟩, by dsimp [c]; omega⟩⟩

private def headEquiv₂ (n : ℕ) : ColorCompProhibit2 (n + 2) ≃ HeadCases n where
  toFun := cutHead₂
  invFun := restoreHead₂
  left_inv := by
    rintro ⟨l, h⟩
    cases l with
    | nil => simp at h
    | cons p l =>
      obtain ⟨k, c⟩ := p
      obtain ⟨hc, hck, _⟩ := h.1 (k, c) (by simp)
      have hsize : k + (l.map Prod.fst).sum = n + 2 := h.2
      apply Subtype.ext
      by_cases hkc : k = c
      · subst k
        by_cases hc₁ : c = 1
        · subst c
          simp [cutHead₂, restoreHead₂]
        · have he : n + 2 - (n + 2 - c) = c := by omega
          simp [cutHead₂, restoreHead₂, hc₁, he]
      · have hk : 1 ≤ k := hc.trans hck
        simp [cutHead₂, restoreHead₂, hkc, Nat.sub_add_cancel hk]
  right_inv := by
    rintro (⟨l, h⟩ | ⟨l, h⟩ | ⟨⟨i, hi⟩, ⟨l, hl, hs⟩⟩)
    · cases l with
      | nil => simp at h
      | cons p l =>
        obtain ⟨k, c⟩ := p
        have hck : c ≤ k := (h.1 (k, c) (by simp)).2.1
        simp [restoreHead₂, cutHead₂, show k + 1 ≠ c by omega]
    · simp [restoreHead₂, cutHead₂]
    · have hc₁ : n + 2 - i ≠ 1 := by omega
      have he : n + 2 - (n + 2 - i) = i := by omega
      let j : Fin n := ⟨n + 2 - (n + 2 - i), by omega⟩
      have hsTail : (l.map Prod.fst).sum = i := hs
      let q : ColorCompProhibit2 j := ⟨l, hl, hsTail.trans he.symm⟩
      have hσ : (⟨j, q⟩ : Σ i : Fin n, ColorCompProhibit2 i) = ⟨⟨i, hi⟩, ⟨l, hl, hs⟩⟩ :=
        Sigma.subtype_ext (Fin.ext he) rfl
      simpa [restoreHead₂, cutHead₂, hc₁, j, q] using
        congrArg (fun s => (Sum.inr (Sum.inr s) : HeadCases n)) hσ

private noncomputable abbrev countA (n : ℕ) : ℤ := ccoProhibited 1 n
private noncomputable abbrev countB (n : ℕ) : ℤ := ccoProhibit2 n

private theorem countB_split (n : ℕ) :
    countB (n + 2) = 2 * countB (n + 1) + ∑ i ∈ Finset.range n, countB i := by
  classical
  have (m : ℕ) : Finite (ColorCompProhibit2 m) := prohibit2_finite m
  have hf (i : Fin n) : Finite (ColorCompProhibit2 i) := prohibit2_finite i
  let (i : Fin n) : Fintype (ColorCompProhibit2 i) := Fintype.ofFinite _
  have : Finite (Σ i : Fin n, ColorCompProhibit2 i) := Finite.of_fintype _
  change (Nat.card (ColorCompProhibit2 (n + 2)) : ℤ) = _
  rw [Nat.card_congr (headEquiv₂ n)]
  unfold HeadCases
  rw [Nat.card_sum, Nat.card_sum, @Nat.card_sigma _ _ _ hf]
  push_cast
  change countB (n + 1) + (countB (n + 1) + ∑ i : Fin n, countB i) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => countB i) n]
  omega

private theorem countB_step (n : ℕ) :
    countB (n + 3) = 3 * countB (n + 2) - 2 * countB (n + 1) + countB n := by
  have h := countB_split (n + 1)
  rw [Finset.sum_range_succ] at h
  linear_combination h - countB_split n

private theorem ccoProhibitedZ_nat (n : ℕ) : ccoProhibitedZ 1 n = countA n := by
  simp [ccoProhibitedZ]

private theorem countA_step (n : ℕ) :
    countA (n + 3) = 2 * countA (n + 2) - countA (n + 1) + countA n := by
  have h := ccoProhibitedZ_recurrence 1 (by decide) (↑(n + 3) : ℤ) (by omega)
  have h₁ : (↑(n + 3) : ℤ) - 1 = ↑(n + 2) := by omega
  have h₂ : (↑(n + 3) : ℤ) - 2 = ↑(n + 1) := by omega
  have h₃ : (↑(n + 2) : ℤ) - 2 = ↑n := by omega
  simp only [Nat.cast_one, h₁, h₂, h₃, ccoProhibitedZ_nat] at h
  linear_combination h

private theorem emptyComposition_card (P : ℕ × ℕ → Prop)
    (hpos : ∀ p, P p → 1 ≤ p.1) :
    Nat.card {l : List (ℕ × ℕ) // (∀ p ∈ l, P p) ∧ (l.map Prod.fst).sum = 0} = 1 := by
  let e : {l : List (ℕ × ℕ) // (∀ p ∈ l, P p) ∧ (l.map Prod.fst).sum = 0} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨[], by simp⟩, by
      rintro ⟨l, hl, hs⟩
      cases l with
      | nil => rfl
      | cons p l =>
        have hp := hpos p (hl p (by simp))
        simp only [List.map_cons, List.sum_cons] at hs
        omega,
      fun _ => rfl⟩
  rw [Nat.card_congr e]
  simp

private theorem countA_zero : countA 0 = 1 := by
  exact_mod_cast emptyComposition_card
    (fun p => 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≠ 1 ∧ p.2 ≠ 1 + 1) (fun _ hp => hp.1.trans hp.2.1)

private theorem countA_small (n : ℕ) (hn : 0 < n) (hn' : n < 3) : countA n = 0 := by
  have : IsEmpty (ColorCompProhibited 1 n) := ⟨by
    rintro ⟨l, hl, hs⟩
    cases l with
    | nil => simp at hs; omega
    | cons p l =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hl p (by simp)
      simp only [List.map_cons, List.sum_cons] at hs
      omega⟩
  simp [ccoProhibited, Nat.card_of_isEmpty]

private theorem countB_one : countB 1 = 1 := by
  let e : ColorCompProhibit2 1 ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨[(1, 1)], by simp⟩, by
      rintro ⟨l, hl, hs⟩
      cases l with
      | nil => simp at hs
      | cons p l =>
        obtain ⟨k, c⟩ := p
        obtain ⟨hc, hck, _⟩ := hl (k, c) (by simp)
        have hs' : k + (l.map Prod.fst).sum = 1 := hs
        cases l with
        | nil =>
          have hk : k = 1 := by simpa using hs'
          have hc' : c = 1 := by omega
          subst k c
          rfl
        | cons q l =>
          obtain ⟨hq, hqk, _⟩ := hl q (by simp)
          simp only [List.map_cons, List.sum_cons] at hs'
          omega,
      fun _ => rfl⟩
  simp [ccoProhibit2, Nat.card_congr e]

private theorem countB_zero : countB 0 = 1 := by
  exact_mod_cast emptyComposition_card
    (fun p => 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.2 ≠ 2) (fun _ hp => hp.1.trans hp.2.1)

private theorem countA_initial : countA 3 = 1 ∧ countA 6 = 5 ∧ countA 9 = 28 := by
  have a₁ := countA_small 1 (by decide) (by decide)
  have a₂ := countA_small 2 (by decide) (by decide)
  have a₃ : countA 3 = 1 := by simpa [countA_zero, a₁, a₂] using countA_step 0
  have a₄ : countA 4 = 2 := by simpa [a₁, a₂, a₃] using countA_step 1
  have a₅ : countA 5 = 3 := by simpa [a₂, a₃, a₄] using countA_step 2
  have a₆ : countA 6 = 5 := by simpa [a₃, a₄, a₅] using countA_step 3
  have a₇ : countA 7 = 9 := by simpa [a₄, a₅, a₆] using countA_step 4
  have a₈ : countA 8 = 16 := by simpa [a₅, a₆, a₇] using countA_step 5
  have a₉ : countA 9 = 28 := by simpa [a₆, a₇, a₈] using countA_step 6
  exact ⟨a₃, a₆, a₉⟩

private theorem countB_initial : countB 1 = 1 ∧ countB 3 = 5 ∧ countB 5 = 28 := by
  have b₂ : countB 2 = 2 := by simpa [countB_one] using countB_split 0
  have b₃ : countB 3 = 5 := by simpa [countB_zero, countB_one, b₂] using countB_step 0
  have b₄ : countB 4 = 12 := by simpa [countB_one, b₂, b₃] using countB_step 1
  have b₅ : countB 5 = 28 := by simpa [b₂, b₃, b₄] using countB_step 2
  exact ⟨countB_one, b₃, b₅⟩

-- Eliminate the intermediate terms by taking a linear combination of shifted recurrences.
private theorem threeSection (n : ℕ) :
    countA (n + 9) = 5 * countA (n + 6) + 2 * countA (n + 3) + countA n := by
  have h₁ := countA_step (n + 1)
  have h₂ := countA_step (n + 2)
  have h₄ := countA_step (n + 4)
  have h₅ := countA_step (n + 5)
  have h₆ := countA_step (n + 6)
  simp only [Nat.add_assoc] at h₁ h₂ h₄ h₅ h₆
  linear_combination h₆ + 2 * h₅ + 3 * h₄ - h₂ + h₁ + countA_step n

private theorem twoSection (n : ℕ) :
    countB (n + 6) = 5 * countB (n + 4) + 2 * countB (n + 2) + countB n := by
  have h₁ := countB_step (n + 1)
  have h₂ := countB_step (n + 2)
  have h₃ := countB_step (n + 3)
  simp only [Nat.add_assoc] at h₁ h₂ h₃
  linear_combination h₃ + 3 * h₂ + 2 * h₁ + countB_step n

/-- **n-color compositions avoiding colors 1 and 2 versus avoiding color 2.** For a natural number
$m$, let $\operatorname{cco}_{\widehat{1,2}}(m)$ be the number of $n$-color compositions of $m$ in
which no part has color $1$ or $2$, and let $\operatorname{cco}_{\hat 2}(m)$ be the number in which
no part has color $2$. Then for every natural number $k \ge 1$,
$\operatorname{cco}_{\widehat{1,2}}(3k) = \operatorname{cco}_{\hat 2}(2k-1)$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 14. -/
public theorem ccoProhibited_one_three_mul (k : ℕ) (hk : 1 ≤ k) :
    ccoProhibited 1 (3 * k) = ccoProhibit2 (2 * k - 1) := by
  let a (j : ℕ) := countA (3 * (j + 1))
  let b (j : ℕ) := countB (2 * j + 1)
  have ha (j : ℕ) : a (j + 3) = 5 * a (j + 2) + 2 * a (j + 1) + a j := by
    have h := threeSection (3 * (j + 1))
    simpa [a, Nat.mul_add, Nat.add_assoc] using h
  have hb (j : ℕ) : b (j + 3) = 5 * b (j + 2) + 2 * b (j + 1) + b j := by
    have h := twoSection (2 * j + 1)
    simpa [b, Nat.mul_add, Nat.add_assoc] using h
  have agree (j : ℕ) : a j = b j ∧ a (j + 1) = b (j + 1) ∧ a (j + 2) = b (j + 2) := by
    induction j with
    | zero =>
      obtain ⟨a₀, a₁, a₂⟩ := countA_initial
      obtain ⟨b₀, b₁, b₂⟩ := countB_initial
      exact ⟨a₀.trans b₀.symm, a₁.trans b₁.symm, a₂.trans b₂.symm⟩
    | succ j ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      change a (j + 3) = b (j + 3)
      rw [ha, hb, ih.1, ih.2.1, ih.2.2]
  have h := (agree (k - 1)).1
  dsimp [a, b] at h
  rw [Nat.sub_add_cancel hk, show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at h
  exact_mod_cast h

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted
