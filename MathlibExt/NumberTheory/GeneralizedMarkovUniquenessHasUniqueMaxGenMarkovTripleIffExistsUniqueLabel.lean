/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

/-!
# Unique maximal triple via the fraction labeling

This module proves that a generalized Markov number is the maximum of a unique
generalized Markov triple up to order if and only if exactly one fraction in
`[0, 1]` carries it as a label.

## References

* Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 4.1.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Fraction labeling of generalized Markov numbers.** Let $k$ be a natural number. Write a
fraction $n/d$ as the pair $(n, d)$ of natural numbers, with $1/0$ standing for $\infty$. Let
$FT$ be the Farey tree and $MT(k)$ the $k$-generalized Markov tree, with vertices of both
indexed by finite paths of left and right steps from the root. A natural number $m$ carries the
label $q$, written $m = m_q$, when there are a path $w$ and a position $i \in \{1, 2, 3\}$ such
that the $i$-th entry of the vertex of $FT$ at $w$ is $q$ and the $i$-th entry of the vertex of
$MT(k)$ at $w$ is $m$.

On fractions in $[0, 1]$ this gives $m_{0/1} = 1$, $m_{1/1} = k + 2$ and, for $t \in (0, 1)$,
the number $m_t$ of Gyoda and Maruyama.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 4. -/
public def IsGenMarkovLabel (k : ℕ) (q : ℕ × ℕ) (m : ℕ) : Prop :=
  ∃ w, ((fareyTree w).1 = q ∧ (genMarkovTree k w).1 = m) ∨
    ((fareyTree w).2.1 = q ∧ (genMarkovTree k w).2.1 = m) ∨
    ((fareyTree w).2.2 = q ∧ (genMarkovTree k w).2.2 = m)

private theorem child_middle_ge (k : ℕ) (w : List Bool) (d : Bool)
    (hle1 : (genMarkovTree k w).1 ≤ (genMarkovTree k w).2.1)
    (hle2 : (genMarkovTree k w).2.2 ≤ (genMarkovTree k w).2.1) :
    (genMarkovTree k w).2.1 ≤ (genMarkovTree k (w ++ [d])).2.1 := by
  have ht := (genMarkovTree_isGenMarkovTriple_and_once k).1 w
  rw [genMarkovTree_append_singleton]
  cases d
  · dsimp only [genMarkovVieta]
    apply (Nat.le_div_iff_mul_le ht.2.2.1).mpr
    have hm := Nat.mul_le_mul_left (genMarkovTree k w).2.1 hle2
    nlinarith only [hm, Nat.zero_le ((genMarkovTree k w).1 ^ 2),
      Nat.zero_le (k * (genMarkovTree k w).1 * (genMarkovTree k w).2.1)]
  · dsimp only [genMarkovVieta]
    apply (Nat.le_div_iff_mul_le ht.1).mpr
    have hm := Nat.mul_le_mul_left (genMarkovTree k w).2.1 hle1
    nlinarith only [hm, Nat.zero_le ((genMarkovTree k w).2.2 ^ 2),
      Nat.zero_le (k * (genMarkovTree k w).2.1 * (genMarkovTree k w).2.2)]

private theorem tree_middle_ge (k : ℕ) (w : List Bool) :
    (genMarkovTree k w).1 ≤ (genMarkovTree k w).2.1 ∧
    (genMarkovTree k w).2.2 ≤ (genMarkovTree k w).2.1 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [genMarkovTree_nil]
    omega
  | append_singleton w d ih =>
    have hb := child_middle_ge k w d ih.1 ih.2
    rw [genMarkovTree_append_singleton]
    cases d
    · rw [genMarkovTree_append_singleton] at hb
      dsimp only [genMarkovVieta] at hb ⊢
      exact ⟨ih.1.trans hb, hb⟩
    · rw [genMarkovTree_append_singleton] at hb
      dsimp only [genMarkovVieta] at hb ⊢
      exact ⟨hb, ih.2.trans hb⟩

private theorem tree_middle_ge_two (k : ℕ) (w : List Bool) :
    2 ≤ (genMarkovTree k w).2.1 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [genMarkovTree_nil]
    omega
  | append_singleton w d ih =>
    exact ih.trans (child_middle_ge k w d (tree_middle_ge k w).1 (tree_middle_ge k w).2)

private theorem genMarkovTree_map_not (k : ℕ) (w : List Bool) :
    genMarkovTree k (w.map Bool.not) =
    ((genMarkovTree k w).2.2, (genMarkovTree k w).2.1, (genMarkovTree k w).1) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, genMarkovTree_nil]
  | append_singleton w d ih =>
    have hmap : (w ++ [d]).map Bool.not = w.map Bool.not ++ [d.not] := by simp
    rw [hmap, genMarkovTree_append_singleton, genMarkovTree_append_singleton, ih]
    generalize genMarkovTree k w = t
    obtain ⟨a, b, c⟩ := t
    cases d
    · simp only [Bool.not_false, genMarkovVieta_true, genMarkovVieta_false]
      have h : b ^ 2 + k * b * a + a ^ 2 = a ^ 2 + k * a * b + b ^ 2 := by ring
      rw [h]
    · simp only [Bool.not_true, genMarkovVieta_true, genMarkovVieta_false]
      have h : c ^ 2 + k * c * b + b ^ 2 = b ^ 2 + k * b * c + c ^ 2 := by ring
      rw [h]

private def fareySwap (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((t.2.2.2, t.2.2.1), (t.2.1.2, t.2.1.1), (t.1.2, t.1.1))

private theorem fareyStep_swap (d : Bool) (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    fareyTreeStep (fareySwap t) d.not = fareySwap (fareyTreeStep t d) := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := z
  cases d
  · simp only [Bool.not_false, fareySwap, fareyTreeStep_false, fareyTreeStep_true,
      Prod.mk.injEq, true_and, and_true]
    omega
  · simp only [Bool.not_true, fareySwap, fareyTreeStep_false, fareyTreeStep_true,
      Prod.mk.injEq, true_and, and_true]
    omega

private theorem fareyTree_map_not (w : List Bool) :
    fareyTree (w.map Bool.not) = fareySwap (fareyTree w) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, fareyTree_nil, fareySwap]
  | append_singleton w d ih =>
    have hmap : (w ++ [d]).map Bool.not = w.map Bool.not ++ [d.not] := by simp
    rw [hmap, fareyTree_append_singleton, fareyTree_append_singleton, ih]
    exact fareyStep_swap d (fareyTree w)

private theorem farey_middle_pos (w : List Bool) :
    0 < (fareyTree w).2.1.1 ∧ 0 < (fareyTree w).2.1.2 := by
  obtain ⟨hlt, hrt⟩ := (fareyTree_properties).2.2.2 w
  constructor
  · by_contra hz
    have hz0 : (fareyTree w).2.1.1 = 0 := by omega
    rw [hz0, Nat.zero_mul] at hlt
    omega
  · by_contra hz
    have hz0 : (fareyTree w).2.1.2 = 0 := by omega
    rw [hz0, Nat.mul_zero] at hrt
    omega

private theorem farey_middle_coprime (w : List Bool) :
    Nat.Coprime (fareyTree w).2.1.1 (fareyTree w).2.1.2 :=
  ((fareyTree_properties).2.1 w).2.1

private theorem first_eq_zero_one_of_markov_one (k : ℕ) (w : List Bool)
    (h : (genMarkovTree k w).1 = 1) : (fareyTree w).1 = (0, 1) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [fareyTree_nil]
  | append_singleton w d ih =>
    have h2 : 2 ≤ (genMarkovTree k w).2.1 := tree_middle_ge_two k w
    rw [genMarkovTree_append_singleton] at h
    rw [fareyTree_append_singleton] at ⊢
    generalize genMarkovTree k w = t at *
    generalize fareyTree w = s at *
    obtain ⟨a, b, c⟩ := t
    obtain ⟨x, y, z⟩ := s
    cases d
    · simp only [genMarkovVieta_false, fareyTreeStep_false] at h ⊢
      exact ih h
    · simp only [genMarkovVieta_true, fareyTreeStep_true] at h ⊢
      simp only [] at h2
      have hF : False := by omega
      exact hF.elim

private theorem last_eq_one_zero_of_markov_one (k : ℕ) (w : List Bool)
    (h : (genMarkovTree k w).2.2 = 1) : (fareyTree w).2.2 = (1, 0) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [fareyTree_nil]
  | append_singleton w d ih =>
    have h2 : 2 ≤ (genMarkovTree k w).2.1 := tree_middle_ge_two k w
    rw [genMarkovTree_append_singleton] at h
    rw [fareyTree_append_singleton] at ⊢
    generalize genMarkovTree k w = t at *
    generalize fareyTree w = s at *
    obtain ⟨a, b, c⟩ := t
    obtain ⟨x, y, z⟩ := s
    cases d
    · simp only [genMarkovVieta_false, fareyTreeStep_false] at h ⊢
      simp only [] at h2
      have hF : False := by omega
      exact hF.elim
    · simp only [genMarkovVieta_true, fareyTreeStep_true] at h ⊢
      exact ih h

private theorem triple_eq {t : ℕ × ℕ × ℕ} {a b c : ℕ}
    (h1 : t.1 = a) (h2 : t.2.1 = b) (h3 : t.2.2 = c) : t = (a, b, c) :=
  Prod.ext h1 (Prod.ext h2 h3)

private theorem middle_swap_label (k : ℕ) (w : List Bool) :
    (fareyTree (w.map Bool.not)).2.1 = ((fareyTree w).2.1.2, (fareyTree w).2.1.1) ∧
    (genMarkovTree k (w.map Bool.not)).2.1 = (genMarkovTree k w).2.1 := by
  constructor
  · simp only [fareyTree_map_not, fareySwap]
  · simp only [genMarkovTree_map_not]

private theorem path_of_maximal (k : ℕ) (a b c : ℕ) (hb1 : b ≠ 1)
    (h : IsGenMarkovTriple k a b c) (ha : a ≤ b) (hc : c ≤ b) :
    ∃ w, genMarkovTree k w = (a, b, c) := by
  obtain ⟨halt, hcgt⟩ : a < b ∧ c < b := by
    constructor
    · apply lt_of_le_of_ne ha
      intro he
      have hp := h.pairwise_coprime.1
      rw [he, Nat.coprime_self] at hp
      exact hb1 hp
    · apply lt_of_le_of_ne hc
      intro he
      have hp := h.pairwise_coprime.2.1
      rw [he, Nat.coprime_self] at hp
      exact hb1 hp
  obtain ⟨w, hw, -⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 a b c h halt hcgt
  exact ⟨w, hw⟩

private theorem markov_path_unique (k : ℕ) (a b c : ℕ) (h : IsGenMarkovTriple k a b c)
    (ha : a < b) (hc : c < b) (v v' : List Bool)
    (hv : genMarkovTree k v = (a, b, c)) (hv' : genMarkovTree k v' = (a, b, c)) :
    v = v' := by
  obtain ⟨w0, hw0, huniq0⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).2 a b c h ha hc
  rw [huniq0 v hv, huniq0 v' hv']

private theorem farey_path_unique (v v' : List Bool) (q : ℕ × ℕ)
    (hpos1 : 0 < q.1) (hpos2 : 0 < q.2) (hcop : Nat.Coprime q.1 q.2)
    (hv : (fareyTree v).2.1 = q) (hv' : (fareyTree v').2.1 = q) : v = v' := by
  obtain ⟨w0, hw0, huniq0⟩ := (fareyTree_properties).2.2.1 q.1 q.2 hpos1 hpos2 hcop
  rw [huniq0 v hv, huniq0 v' hv']

private theorem swap_eq_of_le {q q' : ℕ × ℕ}
    (hq : q.1 ≤ q.2) (hq' : q'.1 ≤ q'.2) (hqq : q' = (q.2, q.1)) : q' = q := by
  have hle : q.2 ≤ q.1 := by
    rw [hqq] at hq'
    simpa only [] using hq'
  have he : q.1 = q.2 := le_antisymm hq hle
  rw [hqq]
  exact Prod.ext he.symm he

private theorem vieta_fst_false (k : ℕ) (t : ℕ × ℕ × ℕ) :
    (genMarkovVieta k false t).1 = t.1 := by
  obtain ⟨a, b, c⟩ := t
  rfl

private theorem vieta_fst_true (k : ℕ) (t : ℕ × ℕ × ℕ) :
    (genMarkovVieta k true t).1 = t.2.1 := by
  obtain ⟨a, b, c⟩ := t
  rfl

private theorem vieta_lst_false (k : ℕ) (t : ℕ × ℕ × ℕ) :
    (genMarkovVieta k false t).2.2 = t.2.1 := by
  obtain ⟨a, b, c⟩ := t
  rfl

private theorem vieta_lst_true (k : ℕ) (t : ℕ × ℕ × ℕ) :
    (genMarkovVieta k true t).2.2 = t.2.2 := by
  obtain ⟨a, b, c⟩ := t
  rfl

private theorem farey_fst_false (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    (fareyTreeStep t false).1 = t.1 := by
  obtain ⟨x, y, z⟩ := t
  rfl

private theorem farey_fst_true (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    (fareyTreeStep t true).1 = t.2.1 := by
  obtain ⟨x, y, z⟩ := t
  rfl

private theorem farey_lst_false (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    (fareyTreeStep t false).2.2 = t.2.1 := by
  obtain ⟨x, y, z⟩ := t
  rfl

private theorem farey_lst_true (t : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    (fareyTreeStep t true).2.2 = t.2.2 := by
  obtain ⟨x, y, z⟩ := t
  rfl

private theorem first_is_middle (k : ℕ) (w : List Bool)
    (hb : (genMarkovTree k w).1 ≠ 1) :
    ∃ v, (fareyTree v).2.1 = (fareyTree w).1 ∧
      (genMarkovTree k v).2.1 = (genMarkovTree k w).1 := by
  induction w using List.reverseRecOn with
  | nil =>
    have h1 : (genMarkovTree k []).1 = 1 := by simp only [genMarkovTree_nil]
    exact absurd h1 hb
  | append_singleton w d ih =>
    rw [genMarkovTree_append_singleton] at hb
    rw [fareyTree_append_singleton, genMarkovTree_append_singleton] at ⊢
    cases d
    · rw [vieta_fst_false] at hb
      rw [vieta_fst_false, farey_fst_false] at ⊢
      exact ih hb
    · rw [vieta_fst_true] at hb
      rw [vieta_fst_true, farey_fst_true] at ⊢
      exact ⟨w, rfl, rfl⟩

private theorem last_is_middle (k : ℕ) (w : List Bool)
    (hb : (genMarkovTree k w).2.2 ≠ 1) :
    ∃ v, (fareyTree v).2.1 = (fareyTree w).2.2 ∧
      (genMarkovTree k v).2.1 = (genMarkovTree k w).2.2 := by
  induction w using List.reverseRecOn with
  | nil =>
    have h1 : (genMarkovTree k []).2.2 = 1 := by simp only [genMarkovTree_nil]
    exact absurd h1 hb
  | append_singleton w d ih =>
    rw [genMarkovTree_append_singleton] at hb
    rw [fareyTree_append_singleton, genMarkovTree_append_singleton] at ⊢
    cases d
    · rw [vieta_lst_false] at hb
      rw [vieta_lst_false, farey_lst_false] at ⊢
      exact ⟨w, rfl, rfl⟩
    · rw [vieta_lst_true] at hb
      rw [vieta_lst_true, farey_lst_true] at ⊢
      exact ih hb

private theorem label_is_middle (k : ℕ) (q : ℕ × ℕ) (b : ℕ) (hb1 : b ≠ 1)
    (h : IsGenMarkovLabel k q b) :
    ∃ v, (fareyTree v).2.1 = q ∧ (genMarkovTree k v).2.1 = b := by
  obtain ⟨w, hw | hw | hw⟩ := h
  · obtain ⟨hq, hm⟩ := hw
    have hne : (genMarkovTree k w).1 ≠ 1 := by rwa [hm]
    obtain ⟨v, hv1, hv2⟩ := first_is_middle k w hne
    rw [hq] at hv1
    rw [hm] at hv2
    exact ⟨v, hv1, hv2⟩
  · obtain ⟨hq, hm⟩ := hw
    exact ⟨w, hq, hm⟩
  · obtain ⟨hq, hm⟩ := hw
    have hne : (genMarkovTree k w).2.2 ≠ 1 := by rwa [hm]
    obtain ⟨v, hv1, hv2⟩ := last_is_middle k w hne
    rw [hq] at hv1
    rw [hm] at hv2
    exact ⟨v, hv1, hv2⟩

/-- **Unique maximal triple via the fraction labeling.** Let $k$ be a natural number and $b$
a $k$-generalized Markov number. Then $b$ is the maximum of a unique $k$-generalized Markov
triple up to order if and only if there is exactly one pair $(n, d)$ of natural numbers with
$n \le d$ such that $b$ is a label of the fraction $n/d$ in the fraction labeling of
$k$-generalized Markov numbers.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 4.1. -/
public theorem hasUniqueMaxGenMarkovTriple_iff_existsUnique_label {k b : ℕ}
    (hb : IsGenMarkovNumber k b) :
    HasUniqueMaxGenMarkovTriple k b ↔ ∃! q : ℕ × ℕ, q.1 ≤ q.2 ∧ IsGenMarkovLabel k q b := by
  by_cases hb1 : b = 1
  · subst hb1
    have lhs1 : HasUniqueMaxGenMarkovTriple k 1 := by
      refine ⟨1, 1, isGenMarkovTriple_one_one_one k, le_rfl, le_rfl, ?_⟩
      intro a' c' ht' ha' hc'
      have ha0 := ht'.1
      have hc0 := ht'.2.2.1
      have ha1 : a' = 1 := by omega
      have hc1 : c' = 1 := by omega
      exact Or.inl ⟨ha1, hc1⟩
    have rhs1 : ∃! q : ℕ × ℕ, q.1 ≤ q.2 ∧ IsGenMarkovLabel k q 1 := by
      refine ⟨(0, 1), ⟨by decide, ?_⟩, ?_⟩
      · exact ⟨[], Or.inl ⟨by rw [fareyTree_nil], by rw [genMarkovTree_nil]⟩⟩
      · intro q' hq'
        obtain ⟨hle, w, hw | hw | hw⟩ := hq'
        · obtain ⟨hq, hm⟩ := hw
          exact hq.symm.trans (first_eq_zero_one_of_markov_one k w hm)
        · obtain ⟨hq, hm⟩ := hw
          have h2 := tree_middle_ge_two k w
          have hF : False := by omega
          exact hF.elim
        · obtain ⟨hq, hm⟩ := hw
          have hq0 := last_eq_one_zero_of_markov_one k w hm
          have hqq : q' = (1, 0) := hq.symm.trans hq0
          rw [hqq] at hle
          simp only [] at hle
          have hF : False := by omega
          exact hF.elim
    exact ⟨fun _ => rhs1, fun _ => lhs1⟩
  · constructor
    · intro huniq
      obtain ⟨a0, c0, ht0, ha0, hc0, huniq'⟩ := huniq
      obtain ⟨w0, hw0⟩ := path_of_maximal k a0 b c0 hb1 ht0 ha0 hc0
      have hmid0 : (genMarkovTree k w0).2.1 = b := by rw [hw0]
      have hex : ∃ q : ℕ × ℕ, q.1 ≤ q.2 ∧ IsGenMarkovLabel k q b := by
        by_cases hle : (fareyTree w0).2.1.1 ≤ (fareyTree w0).2.1.2
        · exact ⟨(fareyTree w0).2.1, hle, w0, Or.inr (Or.inl ⟨rfl, hmid0⟩)⟩
        · have hle' : (fareyTree w0).2.1.2 ≤ (fareyTree w0).2.1.1 := by omega
          obtain ⟨hswap1, hswap2⟩ := middle_swap_label k w0
          rw [hmid0] at hswap2
          exact ⟨((fareyTree w0).2.1.2, (fareyTree w0).2.1.1), hle',
            w0.map Bool.not, Or.inr (Or.inl ⟨hswap1, hswap2⟩)⟩
      obtain ⟨q0, hq0le, hq0lab⟩ := hex
      refine ⟨q0, ⟨hq0le, hq0lab⟩, ?_⟩
      intro q' hq'
      obtain ⟨hq'le, hq'lab⟩ := hq'
      obtain ⟨v, hvfarey, hvmarkov⟩ := label_is_middle k q0 b hb1 hq0lab
      obtain ⟨v', hv'farey, hv'markov⟩ := label_is_middle k q' b hb1 hq'lab
      have htV := (genMarkovTree_isGenMarkovTriple_and_once k).1 v
      have htV' := (genMarkovTree_isGenMarkovTriple_and_once k).1 v'
      rw [hvmarkov] at htV
      rw [hv'markov] at htV'
      have hleV := tree_middle_ge k v
      have hleV' := tree_middle_ge k v'
      rw [hvmarkov] at hleV
      rw [hv'markov] at hleV'
      obtain ⟨ha0lt, hc0lt⟩ : a0 < b ∧ c0 < b := by
        constructor
        · apply lt_of_le_of_ne ha0
          intro he
          have hp := ht0.pairwise_coprime.1
          rw [he, Nat.coprime_self] at hp
          exact hb1 hp
        · apply lt_of_le_of_ne hc0
          intro he
          have hp := ht0.pairwise_coprime.2.1
          rw [he, Nat.coprime_self] at hp
          exact hb1 hp
      have htriple_swap : IsGenMarkovTriple k c0 b a0 :=
        ⟨ht0.2.2.1, ht0.2.1, ht0.1, by linear_combination ht0.2.2.2⟩
      obtain e1 | e1 := huniq' _ _ htV hleV.1 hleV.2
      · obtain e2 | e2 := huniq' _ _ htV' hleV'.1 hleV'.2
        · obtain ⟨e1a, e1c⟩ := e1
          obtain ⟨e2a, e2c⟩ := e2
          have hv_eq : genMarkovTree k v = (a0, b, c0) :=
            triple_eq e1a hvmarkov e1c
          have hv'_eq : genMarkovTree k v' = (a0, b, c0) :=
            triple_eq e2a hv'markov e2c
          have hvv : v = v' :=
            markov_path_unique k a0 b c0 ht0 ha0lt hc0lt v v' hv_eq hv'_eq
          rw [hvv] at hvfarey
          exact hv'farey.symm.trans hvfarey
        · obtain ⟨e1a, e1c⟩ := e1
          obtain ⟨e2a, e2c⟩ := e2
          have hv_eq : genMarkovTree k v = (a0, b, c0) :=
            triple_eq e1a hvmarkov e1c
          have hv'_eq : genMarkovTree k v' = (c0, b, a0) :=
            triple_eq e2a hv'markov e2c
          have hmap : genMarkovTree k (v.map Bool.not) = (c0, b, a0) := by
            rw [genMarkovTree_map_not, hv_eq]
          have hvv : v.map Bool.not = v' :=
            markov_path_unique k c0 b a0 htriple_swap hc0lt ha0lt _ _ hmap hv'_eq
          obtain ⟨hswap1, hswap2⟩ := middle_swap_label k v
          rw [hvv, hv'farey, hvfarey] at hswap1
          exact swap_eq_of_le hq0le hq'le hswap1
      · obtain e2 | e2 := huniq' _ _ htV' hleV'.1 hleV'.2
        · obtain ⟨e1a, e1c⟩ := e1
          obtain ⟨e2a, e2c⟩ := e2
          have hv_eq : genMarkovTree k v = (c0, b, a0) :=
            triple_eq e1a hvmarkov e1c
          have hv'_eq : genMarkovTree k v' = (a0, b, c0) :=
            triple_eq e2a hv'markov e2c
          have hmap : genMarkovTree k (v'.map Bool.not) = (c0, b, a0) := by
            rw [genMarkovTree_map_not, hv'_eq]
          have hvv : v'.map Bool.not = v :=
            markov_path_unique k c0 b a0 htriple_swap hc0lt ha0lt _ _ hmap hv_eq
          obtain ⟨hswap1, hswap2⟩ := middle_swap_label k v'
          rw [hvv, hvfarey, hv'farey] at hswap1
          exact (swap_eq_of_le hq'le hq0le hswap1).symm
        · obtain ⟨e1a, e1c⟩ := e1
          obtain ⟨e2a, e2c⟩ := e2
          have hv_eq : genMarkovTree k v = (c0, b, a0) :=
            triple_eq e1a hvmarkov e1c
          have hv'_eq : genMarkovTree k v' = (c0, b, a0) :=
            triple_eq e2a hv'markov e2c
          have hvv : v = v' :=
            markov_path_unique k c0 b a0 htriple_swap hc0lt ha0lt v v' hv_eq hv'_eq
          rw [hvv] at hvfarey
          exact hv'farey.symm.trans hvfarey
    · intro hex
      obtain ⟨q0, hq0, huniq0⟩ := hex
      obtain ⟨hq0le, hq0lab⟩ := hq0
      obtain ⟨v0, hv0farey, hv0markov⟩ := label_is_middle k q0 b hb1 hq0lab
      have htV0 := (genMarkovTree_isGenMarkovTriple_and_once k).1 v0
      rw [hv0markov] at htV0
      have hleV0 := tree_middle_ge k v0
      rw [hv0markov] at hleV0
      refine ⟨_, _, htV0, hleV0.1, hleV0.2, ?_⟩
      intro a1 c1 ht1 ha1 hc1
      obtain ⟨w1, hw1⟩ := path_of_maximal k a1 b c1 hb1 ht1 ha1 hc1
      have hmid1 : (genMarkovTree k w1).2.1 = b := by rw [hw1]
      by_cases hle1 : (fareyTree w1).2.1.1 ≤ (fareyTree w1).2.1.2
      · have hlab1 : IsGenMarkovLabel k (fareyTree w1).2.1 b :=
          ⟨w1, Or.inr (Or.inl ⟨rfl, hmid1⟩)⟩
        have hq1 : (fareyTree w1).2.1 = q0 := huniq0 _ ⟨hle1, hlab1⟩
        have hvv : w1 = v0 := by
          apply farey_path_unique w1 v0 ((fareyTree w1).2.1)
          · exact (farey_middle_pos w1).1
          · exact (farey_middle_pos w1).2
          · exact farey_middle_coprime w1
          · rfl
          · exact hv0farey.trans hq1.symm
        have hMT : (a1, b, c1) = genMarkovTree k v0 := by rw [← hw1, hvv]
        have ha1e : a1 = (genMarkovTree k v0).1 := by rw [← hMT]
        have hc1e : c1 = (genMarkovTree k v0).2.2 := by rw [← hMT]
        exact Or.inl ⟨ha1e, hc1e⟩
      · have hle1' : (fareyTree w1).2.1.2 ≤ (fareyTree w1).2.1.1 := by omega
        obtain ⟨hswap1, hswap2⟩ := middle_swap_label k w1
        rw [hmid1] at hswap2
        have hlab1 : IsGenMarkovLabel k ((fareyTree w1).2.1.2, (fareyTree w1).2.1.1) b :=
          ⟨w1.map Bool.not, Or.inr (Or.inl ⟨hswap1, hswap2⟩)⟩
        have hq1 : ((fareyTree w1).2.1.2, (fareyTree w1).2.1.1) = q0 :=
          huniq0 _ ⟨hle1', hlab1⟩
        have hvv : w1.map Bool.not = v0 := by
          apply farey_path_unique _ _ ((fareyTree w1).2.1.2, (fareyTree w1).2.1.1)
          · exact (farey_middle_pos w1).2
          · exact (farey_middle_pos w1).1
          · exact (farey_middle_coprime w1).symm
          · exact hswap1
          · exact hv0farey.trans hq1.symm
        have hMT : genMarkovTree k v0 = (c1, b, a1) := by
          rw [← hvv, genMarkovTree_map_not, hw1]
        have ha1e : a1 = (genMarkovTree k v0).2.2 := by rw [hMT]
        have hc1e : c1 = (genMarkovTree k v0).1 := by rw [hMT]
        exact Or.inr ⟨ha1e, hc1e⟩

end

end MetaMathlibExt
