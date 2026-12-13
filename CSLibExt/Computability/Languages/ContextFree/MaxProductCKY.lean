/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Probabilistic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The max-product CKY chart

Fix a context-free grammar over a finite terminal alphabet with finitely many nonterminals and a
finite rule set in Chomsky normal form with no empty production, normalized rule weights $q$,
and a sentence $x_1 \dots x_n$ with $n \ge 1$. The max-product CKY chart assigns a score
$\pi(i, j, X)$ to each span $1 \le i \le j \le n$ and nonterminal $X$. On a one-word span it is
the weight $q(X \to x_i)$ of the lexical rule, or $0$ without one. On a longer span it is the
largest product $q(X \to Y Z)\,\pi(i, s, Y)\,\pi(s + 1, j, Z)$ over the binary rules
$X \to Y Z$ of the grammar and the split points $i \le s < j$, with an empty maximum equal to
$0$. The chart is built by recursion on the span length.

The main theorem identifies each entry with a maximum over parse trees. Let $T(i, j, X)$ be the
set of valid derivation trees with root $X$ and yield $x_i \dots x_j$, of any depth. If
$T(i, j, X)$ is nonempty, then $\pi(i, j, X)$ is the largest weight of a tree in it, attained by
one of them. If $T(i, j, X)$ is empty, then $\pi(i, j, X) = 0$.

## Main definitions

* `Cslib.MaxProductCKYWanted.max_product_cky_score`: the max-product CKY chart of a sentence,
  with its two defining laws.

## Main results

* `Cslib.Language.max_product_cky_score_isGreatest`: each chart entry is the largest weight of
  a valid derivation tree with that root and yield, and it is $0$ when there is no such tree.

## References

* Michael Collins, *Probabilistic Context-Free Grammars (PCFGs)*, Columbia University lecture
  notes, §§3.4.1–3.4.3 and Figure 6.
-/

public section

namespace Cslib.MaxProductCKYWanted

open Cslib.Language

-- The chart unfolded `d` times: `chartAux T g q n x d i j X` is the score of the span
-- `i, …, j` at the nonterminal `X` once `d` is at least the span length `j + 1 - i`
-- (`chartAux_congr`).
private noncomputable def chartAux (T : Type*) [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ) (n : ℕ) (x : Fin n → T) :
    ℕ → ℕ → ℕ → g.NT → ℝ
  | 0, _, _, _ => 0
  | d + 1, i, j, X =>
      if i = j then
        if h : 1 ≤ i ∧ i ≤ n then leafWeight T g q X [x ⟨i - 1, by omega⟩] else 0
      else if h : (binRules T g X ×ˢ Finset.Ico i j).Nonempty then
        (binRules T g X ×ˢ Finset.Ico i j).sup' h fun p =>
          q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
            chartAux T g q n x d i p.2 p.1.1 * chartAux T g q n x d (p.2 + 1) j p.1.2
      else 0

-- Any two amounts of unfolding at least the span length give the same score.
private theorem chartAux_congr (T : Type*) [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ) (n : ℕ) (x : Fin n → T) (d : ℕ) :
    ∀ (e i j : ℕ) (X : g.NT), i ≤ j → j + 1 - i ≤ d → j + 1 - i ≤ e →
      chartAux T g q n x d i j X = chartAux T g q n x e i j X := by
  induction d with
  | zero => intro e i j X hij hd _; omega
  | succ d ih =>
      intro e i j X hij hd he
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [chartAux]
      by_cases h1 : i = j
      · rw [ite_eq_left h1, ite_eq_left h1]
      rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : (binRules T g X ×ˢ Finset.Ico i j).Nonempty
      · rw [dite_eq_left h2, dite_eq_left h2]
        refine Finset.sup'_congr h2 rfl fun p hp => ?_
        have hs := Finset.mem_Ico.mp (Finset.mem_product.mp hp).2
        rw [ih e i p.2 p.1.1 hs.1 (by omega) (by omega),
          ih e (p.2 + 1) j p.1.2 (by omega) (by omega) (by omega)]
      · rw [dite_eq_right h2, dite_eq_right h2]

-- The hypotheses `hcnf`, `hnoempty`, `hq` and `hn` and the two finiteness instances belong to
-- the wanted statement and are kept, but the construction of the chart does not use them. For
-- this reason the unused-variables linter is off and `unusedArguments` is silenced here. The name
-- is the wanted statement's, so `defsWithUnderscore` is silenced too.
set_option linter.unusedVariables false in
/-- The max-product CKY chart for a nonempty input and a normalized finite
PCFG in Chomsky normal form without empty productions. Indices are inclusive
and one-based: `x ⟨i - 1, _⟩` is the terminal at position `i`.

Singleton spans have the existing lexical `leafWeight`. Longer spans take
the maximum of `q (X → Y Z) * π i s Y * π (s + 1) j Z` over binary bodies
of `X` and `i ≤ s < j`, with an empty maximum equal to zero. The child
measures `s - i` and `j - (s + 1)` are strictly less than `j - i`. Only scores are specified;
equal products need no tie-breaking or backpointers.

Source: Michael Collins, *Probabilistic Context-Free Grammars*, §§1.1,
3.2 and 3.4.1–3.4.2, equation (1) and Figure 6:
https://www.cs.columbia.edu/~mcollins/courses/nlp2011/notes/pcfgs.pdf. -/
@[nolint unusedArguments defsWithUnderscore]
noncomputable def max_product_cky_score (T : Type*) [Fintype T]
    [DecidableEq T] (g : ContextFreeGrammar T) [Fintype g.NT]
    [DecidableEq g.NT] (hcnf : IsChomskyNormalForm g)
    (hnoempty : ∀ r ∈ g.rules, r.output ≠ [])
    (q : ContextFreeRule T g.NT → ℝ) (hq : IsNormalized T g q)
    (n : ℕ) (hn : 0 < n) (x : Fin n → T) :
    {π : ℕ → ℕ → g.NT → ℝ //
      (∀ (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (X : g.NT),
        π i i X = leafWeight T g q X [x ⟨i - 1, by omega⟩]) ∧
      (∀ (i j : ℕ), 1 ≤ i → i < j → j ≤ n → ∀ X : g.NT,
        let candidates := (binRules T g X) ×ˢ (Finset.Ico i j)
        π i j X = if h : candidates.Nonempty then
          candidates.sup' h (fun p =>
            q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
              π i p.2 p.1.1 * π (p.2 + 1) j p.1.2)
        else 0)} :=
  ⟨fun i j X => chartAux T g q n x (j + 1 - i) i j X, fun i hi hin X => by
    change chartAux T g q n x (i + 1 - i) i i X = _
    rw [Nat.add_sub_cancel_left]
    simp [chartAux, hi, hin],
    fun i j hi hij hjn X => by
    dsimp only
    rw [show j + 1 - i = (j - i) + 1 by omega]
    simp only [chartAux]
    rw [ite_eq_right (show i ≠ j by omega)]
    split_ifs with h
    · refine Finset.sup'_congr h rfl fun p hp => ?_
      have hs := Finset.mem_Ico.mp (Finset.mem_product.mp hp).2
      rw [chartAux_congr T g q n x (j - i) (p.2 + 1 - i) i p.2 p.1.1 hs.1 (by omega) le_rfl,
        chartAux_congr T g q n x (j - i) (j + 1 - (p.2 + 1)) (p.2 + 1) j p.1.2 (by omega)
          (by omega) le_rfl]
    · rfl⟩

end Cslib.MaxProductCKYWanted

namespace Cslib.Language

open Cslib.MaxProductCKYWanted

variable {T : Type*} {g : ContextFreeGrammar T}

-- `(List.ofFn x).extract (i - 1) j` is the subword `x_i … x_j` of the sentence `x`, with
-- one-based inclusive indices.
private theorem length_extract_ofFn {n : ℕ} (x : Fin n → T) {i j : ℕ} (hi : 1 ≤ i)
    (hj : j ≤ n) : ((List.ofFn x).extract (i - 1) j).length = j + 1 - i := by
  rw [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_ofFn]
  omega

private theorem extract_ofFn_self {n : ℕ} (x : Fin n → T) {i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n) : (List.ofFn x).extract (i - 1) i = [x ⟨i - 1, by omega⟩] := by
  apply List.ext_getElem
  · rw [length_extract_ofFn x hi hin, List.length_singleton]
    omega
  · intro k hk _
    have hk0 : k = 0 := by
      rw [length_extract_ofFn x hi hin] at hk
      omega
    subst hk0
    simp

private theorem extract_append_extract {α : Type*} (l : List α) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) : l.extract a b ++ l.extract b c = l.extract a c := by
  simp only [List.extract_eq_take_drop]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    show a + (b - a) = b by omega]

variable [DecidableEq T] [DecidableEq g.NT]

-- A tree of the one-word span `i` rooted at `X` is the leaf for the rule `X → x_i`.
private theorem parse_singleton_iff {n : ℕ} (x : Fin n → T) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (X : g.NT) (t : PDerivTree g.NT T) :
    (IsValidTree T g t ∧ t.rootOf = X ∧ t.yieldOf = (List.ofFn x).extract (i - 1) i) ↔
      t = .leaf X (x ⟨i - 1, by omega⟩) ∧
        (⟨X, [Symbol.terminal (x ⟨i - 1, by omega⟩)]⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
  rw [extract_ofFn_self x hi hin]
  constructor
  · rintro ⟨hV, hroot, hy⟩
    cases t with
    | leaf A a =>
        simp only [PDerivTree.rootOf] at hroot
        simp only [PDerivTree.yieldOf, List.cons.injEq, and_true] at hy
        subst hroot
        subst hy
        exact ⟨rfl, hV⟩
    | node A B C l r =>
        have hlen := congrArg List.length hy
        simp only [PDerivTree.yieldOf, List.length_append, List.length_singleton] at hlen
        have hl0 := List.length_pos_iff.mpr l.yieldOf_ne_nil
        have hr0 := List.length_pos_iff.mpr r.yieldOf_ne_nil
        exfalso
        omega
  · rintro ⟨rfl, hR⟩
    exact ⟨hR, rfl, rfl⟩

-- A tree of a span of two or more words is a binary node over a split point.
private theorem exists_node_of_parse {n : ℕ} (x : Fin n → T) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i < j) (hj : j ≤ n) {X : g.NT} {t : PDerivTree g.NT T}
    (ht : IsValidTree T g t ∧ t.rootOf = X ∧ t.yieldOf = (List.ofFn x).extract (i - 1) j) :
    ∃ (B C : g.NT) (s : ℕ) (l r : PDerivTree g.NT T),
      (⟨X, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ : ContextFreeRule T g.NT) ∈ g.rules ∧
      i ≤ s ∧ s < j ∧
      (IsValidTree T g l ∧ l.rootOf = B ∧ l.yieldOf = (List.ofFn x).extract (i - 1) s) ∧
      (IsValidTree T g r ∧ r.rootOf = C ∧ r.yieldOf = (List.ofFn x).extract (s + 1 - 1) j) ∧
      t = .node X B C l r := by
  obtain ⟨hV, hroot, hy⟩ := ht
  cases t with
  | leaf A a =>
      have hlen := congrArg List.length hy
      simp only [PDerivTree.yieldOf, List.length_singleton] at hlen
      rw [length_extract_ofFn x hi hj] at hlen
      exfalso
      omega
  | node A B C l r =>
      obtain ⟨hR, hl, hr, hVl, hVr⟩ := hV
      simp only [PDerivTree.rootOf] at hroot
      subst hroot
      simp only [PDerivTree.yieldOf] at hy
      have hl0 := List.length_pos_iff.mpr l.yieldOf_ne_nil
      have hr0 := List.length_pos_iff.mpr r.yieldOf_ne_nil
      have hlen := congrArg List.length hy
      rw [List.length_append, length_extract_ofFn x hi hj] at hlen
      have hsplit := extract_append_extract (List.ofFn x)
        (show i - 1 ≤ i - 1 + l.yieldOf.length by omega)
        (show i - 1 + l.yieldOf.length ≤ j by omega)
      rw [← hsplit] at hy
      obtain ⟨hyl, hyr⟩ := List.append_inj hy (by
        rw [length_extract_ofFn x hi (show i - 1 + l.yieldOf.length ≤ n by omega)]
        omega)
      refine ⟨B, C, i - 1 + l.yieldOf.length, l, r, hR, by omega, by omega, ⟨hVl, hl, hyl⟩,
        ⟨hVr, hr, ?_⟩, rfl⟩
      rw [Nat.add_sub_cancel]
      exact hyr

-- A binary rule over two trees of adjacent spans gives a tree of the joined span.
private theorem parse_node {n : ℕ} (x : Fin n → T) {i s j : ℕ} (his : i ≤ s) (hsj : s < j)
    {X B C : g.NT} {l r : PDerivTree g.NT T}
    (hR : (⟨X, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ : ContextFreeRule T g.NT) ∈ g.rules)
    (hl : IsValidTree T g l ∧ l.rootOf = B ∧ l.yieldOf = (List.ofFn x).extract (i - 1) s)
    (hr : IsValidTree T g r ∧ r.rootOf = C ∧ r.yieldOf = (List.ofFn x).extract (s + 1 - 1) j) :
    IsValidTree T g (.node X B C l r) ∧ (PDerivTree.node X B C l r).rootOf = X ∧
      (PDerivTree.node X B C l r).yieldOf = (List.ofFn x).extract (i - 1) j := by
  refine ⟨⟨hR, hl.2.1, hr.2.1, hl.1, hr.1⟩, rfl, ?_⟩
  simp only [PDerivTree.yieldOf, hl.2.2, hr.2.2, Nat.add_sub_cancel]
  exact extract_append_extract _ (by omega) (by omega)

-- The induction on the span length, for any chart obeying the two laws of
-- `max_product_cky_score`: an upper bound on tree weights, a tree attaining the score when
-- there is a tree, and the score `0` when there is none.
private theorem chart_spec (q : ContextFreeRule T g.NT → ℝ) (hq : IsRuleWeight T g q)
    (n : ℕ) (x : Fin n → T) (π : ℕ → ℕ → g.NT → ℝ)
    (h1 : ∀ (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (X : g.NT),
      π i i X = leafWeight T g q X [x ⟨i - 1, by omega⟩])
    (h2 : ∀ (i j : ℕ), 1 ≤ i → i < j → j ≤ n → ∀ X : g.NT,
      let candidates := (binRules T g X) ×ˢ (Finset.Ico i j)
      π i j X = if h : candidates.Nonempty then
        candidates.sup' h (fun p =>
          q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
            π i p.2 p.1.1 * π (p.2 + 1) j p.1.2)
      else 0) (m : ℕ) :
    ∀ (i j : ℕ), j - i = m → 1 ≤ i → i ≤ j → j ≤ n → ∀ X : g.NT,
      (∀ t : PDerivTree g.NT T,
        IsValidTree T g t ∧ t.rootOf = X ∧ t.yieldOf = (List.ofFn x).extract (i - 1) j →
          t.weightOf q ≤ π i j X) ∧
      ((∃ t : PDerivTree g.NT T,
        IsValidTree T g t ∧ t.rootOf = X ∧ t.yieldOf = (List.ofFn x).extract (i - 1) j) →
        ∃ t : PDerivTree g.NT T,
          (IsValidTree T g t ∧ t.rootOf = X ∧ t.yieldOf = (List.ofFn x).extract (i - 1) j) ∧
            t.weightOf q = π i j X) ∧
      ((¬ ∃ t : PDerivTree g.NT T,
        IsValidTree T g t ∧ t.rootOf = X ∧ t.yieldOf = (List.ofFn x).extract (i - 1) j) →
        π i j X = 0) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i j hm hi hij hj X
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · have hπ := h1 i hi hj X
    by_cases hR : (⟨X, [Symbol.terminal (x ⟨i - 1, by omega⟩)]⟩ : ContextFreeRule T g.NT) ∈
        g.rules
    · have hπ' : π i i X = q ⟨X, [Symbol.terminal (x ⟨i - 1, by omega⟩)]⟩ := by
        simp only [hπ, leafWeight]
        rw [ite_eq_left hR]
      refine ⟨fun t ht => ?_, fun _ => ⟨_, (parse_singleton_iff x hi hj X _).mpr ⟨rfl, hR⟩, ?_⟩,
        fun hno => absurd ⟨_, (parse_singleton_iff x hi hj X _).mpr ⟨rfl, hR⟩⟩ hno⟩
      · obtain ⟨rfl, -⟩ := (parse_singleton_iff x hi hj X t).mp ht
        rw [hπ', PDerivTree.weightOf]
      · rw [hπ', PDerivTree.weightOf]
    · have hπ' : π i i X = 0 := by
        simp only [hπ, leafWeight]
        rw [ite_eq_right hR]
      refine ⟨fun t ht => absurd ((parse_singleton_iff x hi hj X t).mp ht).2 hR,
        fun ⟨t, ht⟩ => absurd ((parse_singleton_iff x hi hj X t).mp ht).2 hR, fun _ => hπ'⟩
  · have hπ := h2 i j hi hlt hj X
    dsimp only at hπ
    -- The two child spans of a split point `s` carry the induction hypothesis.
    have ihl := fun s (his : i ≤ s) (hsj : s < j) (B : g.NT) =>
      ih (s - i) (by omega) i s rfl hi his (by omega) B
    have ihr := fun s (his : i ≤ s) (hsj : s < j) (C : g.NT) =>
      ih (j - (s + 1)) (by omega) (s + 1) j rfl (by omega) (by omega) hj C
    have hmem : ∀ {B C : g.NT} {s : ℕ},
        (⟨X, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ : ContextFreeRule T g.NT) ∈
          g.rules → i ≤ s → s < j → ((B, C), s) ∈ binRules T g X ×ˢ Finset.Ico i j :=
      fun hR his hsj => Finset.mem_product.mpr
        ⟨(mem_binRules_iff T g X _ _).mpr hR, Finset.mem_Ico.mpr ⟨his, hsj⟩⟩
    have hub : ∀ t : PDerivTree g.NT T,
        IsValidTree T g t ∧ t.rootOf = X ∧ t.yieldOf = (List.ofFn x).extract (i - 1) j →
          t.weightOf q ≤ π i j X := by
      intro t ht
      obtain ⟨B, C, s, l, r, hR, his, hsj, hl, hr, rfl⟩ := exists_node_of_parse x hi hlt hj ht
      have hp := hmem hR his hsj
      rw [hπ, dite_eq_left ⟨_, hp⟩]
      refine le_trans ?_ (Finset.le_sup' _ hp)
      have hq0 := hq _ hR
      have hwl := weightOf_nonneg_of_valid T g q hq l hl.1
      have hwr := weightOf_nonneg_of_valid T g q hq r hr.1
      have hl' := (ihl s his hsj B).1 l hl
      have hr' := (ihr s his hsj C).1 r hr
      rw [PDerivTree.weightOf]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl' hq0) hr' hwr
        (mul_nonneg hq0 (hwl.trans hl'))
    -- At a candidate whose two child spans both have trees, the node over the attaining trees
    -- has the candidate's value; at any other candidate, the value is `0`.
    have hcand : ∀ p ∈ binRules T g X ×ˢ Finset.Ico i j,
        (∃ t : PDerivTree g.NT T,
          (IsValidTree T g t ∧ t.rootOf = X ∧ t.yieldOf = (List.ofFn x).extract (i - 1) j) ∧
            t.weightOf q = q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
              π i p.2 p.1.1 * π (p.2 + 1) j p.1.2) ∨
        q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
          π i p.2 p.1.1 * π (p.2 + 1) j p.1.2 = 0 := by
      rintro ⟨⟨B, C⟩, s⟩ hp
      dsimp only
      have hR := (mem_binRules_iff T g X B C).mp (Finset.mem_product.mp hp).1
      have hs := Finset.mem_Ico.mp (Finset.mem_product.mp hp).2
      by_cases hL : ∃ l : PDerivTree g.NT T,
          IsValidTree T g l ∧ l.rootOf = B ∧ l.yieldOf = (List.ofFn x).extract (i - 1) s
      · by_cases hRt : ∃ r : PDerivTree g.NT T,
            IsValidTree T g r ∧ r.rootOf = C ∧ r.yieldOf = (List.ofFn x).extract (s + 1 - 1) j
        · obtain ⟨l, hl, hwl⟩ := (ihl s hs.1 hs.2 B).2.1 hL
          obtain ⟨r, hr, hwr⟩ := (ihr s hs.1 hs.2 C).2.1 hRt
          refine Or.inl ⟨.node X B C l r, parse_node x hs.1 hs.2 hR hl hr, ?_⟩
          rw [PDerivTree.weightOf, hwl, hwr]
        · right
          rw [(ihr s hs.1 hs.2 C).2.2 hRt, mul_zero]
      · right
        rw [(ihl s hs.1 hs.2 B).2.2 hL, mul_zero, zero_mul]
    refine ⟨hub, fun ⟨t₀, ht₀⟩ => ?_, fun hno => ?_⟩
    · obtain ⟨B, C, s, l, r, hR, his, hsj, -, -, -⟩ := exists_node_of_parse x hi hlt hj ht₀
      have hne : (binRules T g X ×ˢ Finset.Ico i j).Nonempty := ⟨_, hmem hR his hsj⟩
      obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' hne fun p =>
        q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
          π i p.2 p.1.1 * π (p.2 + 1) j p.1.2
      have hπp : π i j X = q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
          π i p.2 p.1.1 * π (p.2 + 1) j p.1.2 := by
        rw [hπ, dite_eq_left hne, hpeq]
      rcases hcand p hp with ⟨t, ht, hw⟩ | h0
      · exact ⟨t, ht, hw.trans hπp.symm⟩
      · refine ⟨t₀, ht₀, le_antisymm ?_ ?_⟩
        · exact hub t₀ ht₀
        · rw [hπp, h0]
          exact weightOf_nonneg_of_valid T g q hq t₀ ht₀.1
    · rw [hπ]
      split_ifs with hne
      · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' hne fun p =>
          q ⟨X, [Symbol.nonterminal p.1.1, Symbol.nonterminal p.1.2]⟩ *
            π i p.2 p.1.1 * π (p.2 + 1) j p.1.2
        rw [hpeq]
        rcases hcand p hp with ⟨t, ht, -⟩ | h0
        · exact absurd ⟨t, ht⟩ hno
        · exact h0
      · rfl

/-- **Max-product CKY scores are largest parse weights.** Let $g$ be a
context-free grammar over a finite terminal alphabet, with finitely many nonterminals and a
finite rule set in Chomsky normal form with no rule whose right side is empty, and let $q$ be
normalized rule weights on $g$: nonnegative, and summing to $1$ over the rules of each
nonterminal. Fix a sentence $x_1 \dots x_n$ of $n \ge 1$ terminals and let $\pi$ be its
max-product CKY parse score. For a span $1 \le i \le j \le n$ and a nonterminal $X$, let
$T(i, j, X)$ be the set of valid derivation trees with root $X$ and yield $x_i \dots x_j$, and
let $w_q(t)$ be the weight of a tree $t$, the product of the weights of the rules it uses. If
$T(i, j, X)$ is nonempty, then $\pi(i, j, X)$ is the largest value of $w_q$ on $T(i, j, X)$. If
$T(i, j, X)$ is empty, then $\pi(i, j, X) = 0$.

Source: Michael Collins, *Probabilistic Context-Free Grammars (PCFGs)*, Columbia University
lecture notes, §3.4.2, pp. 12–13 ($T(i, j, X)$, $\pi(i, j, X)$ as the largest score of a tree
in $T(i, j, X)$ and $0$ when $T(i, j, X)$ is empty, the base case and equation (1)), Figure 6,
p. 14, and §3.4.3, pp. 13–16 (the justification of the recursion). -/
theorem max_product_cky_score_isGreatest (T : Type*) [Fintype T] [DecidableEq T]
    (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT]
    (hcnf : IsChomskyNormalForm g) (hnoempty : ∀ r ∈ g.rules, r.output ≠ [])
    (q : ContextFreeRule T g.NT → ℝ) (hq : IsNormalized T g q) (n : ℕ) (hn : 0 < n)
    (x : Fin n → T) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (X : g.NT) :
    let π := (max_product_cky_score T g hcnf hnoempty q hq n hn x).1
    let trees := {t : PDerivTree g.NT T | IsValidTree T g t ∧ t.rootOf = X ∧
      t.yieldOf = (List.ofFn x).extract (i - 1) j}
    (trees.Nonempty → IsGreatest ((fun t => t.weightOf q) '' trees) (π i j X)) ∧
      (trees = ∅ → π i j X = 0) := by
  intro π trees
  obtain ⟨hub, hatt, hemp⟩ := chart_spec q hq.1 n x π
    (max_product_cky_score T g hcnf hnoempty q hq n hn x).2.1
    (max_product_cky_score T g hcnf hnoempty q hq n hn x).2.2 (j - i) i j rfl hi hij hj X
  refine ⟨fun hne => ⟨?_, ?_⟩, fun hempty => hemp fun ⟨t, ht⟩ => ?_⟩
  · obtain ⟨t, ht, hw⟩ := hatt hne
    exact ⟨t, ht, hw⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hub t ht
  · have : t ∈ trees := ht
    rw [hempty] at this
    exact this

end Cslib.Language
