/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.SuffixTrie
public import Mathlib.Computability.NFA
public import Mathlib.Data.List.Infix

/-!
# Unmarked compressed suffix tree

Definitions over the suffix-trie states for Ukkonen's unmarked compressed suffix tree.
Background: E. Ukkonen, *On-line construction of suffix trees*, Algorithmica 14 (1995),
249–260, https://doi.org/10.1007/BF01206331.

## Main results

* `step_and_isBranching_of_suffixLink`: a suffix link from `s` to `t` carries every continuation
  symbol of `s` to `t`, so the tail of a branching label is branching, with the same two
  continuation symbols.
* `eq_and_label_eq_of_isEdge`: two compressed edges from one state whose labels start with the
  same symbol have the same target state and the same label.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixTree

/-- For a list `T` and positions `l` and `r`, the inclusive interval substring $T[l..r]$, that is
$\mathrm{extract}\ T\ l\ (r + 1)$: empty when $r + 1 \le l$ or $\mathrm{length}\ T \le l$, and cut
off at the end of `T` when $\mathrm{length}\ T \le r$. -/
def intervalSub {α : Type*} (T : List α) (l r : ℕ) : List α :=
  T.extract l (r + 1)

/-- A trie state is branching when two distinct symbols continue it in the trie. -/
def IsBranching {α : Type*} (T : List α) (s : SuffixTrie.State T) : Prop :=
  ∃ a b : α, a ≠ b ∧
    (∃ t : SuffixTrie.State T, t ∈ (SuffixTrie.automaton T).step s a) ∧
    (∃ t : SuffixTrie.State T, t ∈ (SuffixTrie.automaton T).step s b)

/-- A trie state is a leaf when it has no outgoing trie edge. -/
def IsLeaf {α : Type*} (T : List α) (s : SuffixTrie.State T) : Prop :=
  ∀ (a : α) (t : SuffixTrie.State T), t ∉ (SuffixTrie.automaton T).step s a

/-- Ordinary explicit states: the root, the branching states, and the leaves. -/
def IsExplicit {α : Type*} (T : List α) (s : SuffixTrie.State T) : Prop :=
  s = SuffixTrie.root T ∨ IsBranching T s ∨ IsLeaf T s

/-- For a list `T`, trie states `s` and `t`, and positions `l` and `r`: a compressed edge from
explicit `s` to explicit `t` labelled by $T[l..r]$ with $l \le r < \mathrm{length}\ T$: a maximal
nonempty path, so every strict intermediate prefix lands on an implicit state. -/
def IsEdge {α : Type*} (T : List α) (s t : SuffixTrie.State T) (l r : ℕ) : Prop :=
  IsExplicit T s ∧ IsExplicit T t ∧ l ≤ r ∧ r < T.length ∧
    t.val = s.val ++ intervalSub T l r ∧
    ∀ p : List α, p <+: intervalSub T l r → p ≠ [] → p ≠ intervalSub T l r →
      ∀ u : SuffixTrie.State T, u.val = s.val ++ p → ¬IsExplicit T u

/-- Ordinary tree suffix links: trie suffix links from branching states (or the root)
to explicit states. -/
def TreeSuffixLink {α : Type*} (T : List α) (s t : SuffixTrie.State T) : Prop :=
  (IsBranching T s ∨ s = SuffixTrie.root T) ∧ IsExplicit T t ∧
    SuffixTrie.SuffixLink T s t

/-- For a list `T`, trie states `s` and `p`, and positions `l` and `r`: a reference pair for `p`,
that is, an explicit ancestor `s` and an interval $T[l..r]$ spelling the remaining path, allowing an
empty interval; a nonempty interval has $r < \mathrm{length}\ T$. -/
def IsRefPair {α : Type*} (T : List α) (s : SuffixTrie.State T) (l r : ℕ)
    (p : SuffixTrie.State T) : Prop :=
  IsExplicit T s ∧ p.val = s.val ++ intervalSub T l r ∧ (l ≤ r → r < T.length)

/-- A canonical reference pair: the ancestor is the closest explicit ancestor,
i.e. the longest explicit prefix of the position. -/
def IsCanonical {α : Type*} (T : List α) (s : SuffixTrie.State T) (l r : ℕ)
    (p : SuffixTrie.State T) : Prop :=
  IsRefPair T s l r p ∧
    ∀ s' : SuffixTrie.State T, IsExplicit T s' → s.val <+: s'.val → s'.val <+: p.val →
      s'.val.length ≤ s.val.length

-- Two lists are comparable by prefix, or they continue a common prefix by distinct symbols.
private theorem prefix_or_prefix_or_diverge {α : Type*} :
    ∀ w w' : List α, w <+: w' ∨ w' <+: w ∨
      ∃ (p : List α) (c d : α), c ≠ d ∧ p ++ [c] <+: w ∧ p ++ [d] <+: w'
  | [], _ => Or.inl List.nil_prefix
  | _ :: _, [] => Or.inr (Or.inl List.nil_prefix)
  | x :: xs, y :: ys => by
    by_cases hxy : x = y
    · subst hxy
      rcases prefix_or_prefix_or_diverge xs ys with h | h | ⟨p, c, d, hcd, hc, hd⟩
      · exact Or.inl ((List.prefix_cons_inj x).mpr h)
      · exact Or.inr (Or.inl ((List.prefix_cons_inj x).mpr h))
      · exact Or.inr (Or.inr ⟨x :: p, c, d, hcd, (List.prefix_cons_inj x).mpr hc,
          (List.prefix_cons_inj x).mpr hd⟩)
    · exact Or.inr (Or.inr ⟨[], x, y, hxy, by simp, by simp⟩)

/-- **Tails of branching states are branching.** For a list `T` and trie states `s` and `t` with
an ordinary suffix link from `s` to `t`, that is `s = a t` for a symbol `a` (so `s` is not the
root): every symbol `b` that continues `s` in the suffix trie also continues `t`, and if `s` is
branching then so is `t`, continued by the same two distinct symbols.

Source: E. Ukkonen, *On-line construction of suffix trees*, author's preprint ("To appear in
ALGORITHMICA") of Algorithmica 14 (1995), 249–260, §3, p. 7,
https://www.cs.helsinki.fi/u/ukkonen/SuffixT1withFigs.pdf: "If x̄ is a branching state, then
also f′(x̄) is a branching state." The source counts the root among the branching states by
definition; here a branching state is one continued by two distinct symbols. -/
theorem step_and_isBranching_of_suffixLink {α : Type*} {T : List α}
    {s t : SuffixTrie.State T} (hlink : SuffixTrie.SuffixLink T s t) :
    (∀ b : α, (∃ u, u ∈ (SuffixTrie.automaton T).step s b) →
      ∃ u, u ∈ (SuffixTrie.automaton T).step t b) ∧
    (IsBranching T s → IsBranching T t) := by
  have hstep : ∀ b : α, (∃ u, u ∈ (SuffixTrie.automaton T).step s b) →
      ∃ u, u ∈ (SuffixTrie.automaton T).step t b := by
    rintro b ⟨u, hu⟩
    obtain ⟨c, hc⟩ := hlink
    have hu' : u.val = s.val ++ [b] := hu
    have hinf : t.val ++ [b] <:+: T := by
      have hsuf : t.val ++ [b] <:+ u.val := by
        rw [hu', hc, List.cons_append]
        exact List.suffix_cons c _
      exact hsuf.isInfix.trans u.property
    exact ⟨⟨t.val ++ [b], hinf⟩, rfl⟩
  refine ⟨hstep, ?_⟩
  rintro ⟨a, b, hab, ha, hb⟩
  exact ⟨a, b, hab, hstep a ha, hstep b hb⟩

/-- **A compressed edge is determined by its first symbol.** For a list `T`, a trie state `s`,
and compressed edges from `s` to `t` labelled by $T[l..r]$ and from `s` to `t'` labelled by
$T[l'..r']$ (`IsEdge`) whose labels have the same first symbol: the targets are equal,
`t = t'`, and so are the labels, $T[l..r] = T[l'..r']$. The positions `l`, `r` and `l'`, `r'`
need not be equal: the same label may occur at several positions of `T`.

Source: E. Ukkonen, *On-line construction of suffix trees*, author's preprint ("To appear in
ALGORITHMICA") of Algorithmica 14 (1995), 249–260, §3, p. 7,
https://www.cs.helsinki.fi/u/ukkonen/SuffixT1withFigs.pdf: "Each s can have at most one
a–transition for each a ∈ Σ." The source stores one pointer pair for each transition; here only
the target state and the label are unique. -/
theorem eq_and_label_eq_of_isEdge {α : Type*} {T : List α} {s t t' : SuffixTrie.State T}
    {l r l' r' : ℕ} (he : IsEdge T s t l r) (he' : IsEdge T s t' l' r')
    (hhead : (intervalSub T l r).head? = (intervalSub T l' r').head?) :
    t = t' ∧ intervalSub T l r = intervalSub T l' r' := by
  obtain ⟨-, ht, hlr, hrT, htv, hmax⟩ := he
  obtain ⟨-, ht', hlr', hrT', htv', hmax'⟩ := he'
  have hne : intervalSub T l r ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [intervalSub] at this
    omega
  have hne' : intervalSub T l' r' ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [intervalSub] at this
    omega
  generalize intervalSub T l r = w at *
  generalize intervalSub T l' r' = w' at *
  have key : w = w' := by
    rcases prefix_or_prefix_or_diverge w w' with h | h | ⟨p, c, d, hcd, hc, hd⟩
    · by_contra hneq
      exact hmax' w h hne hneq t htv ht
    · by_contra hneq
      exact hmax w' h hne' (Ne.symm hneq) t' htv' ht'
    · exfalso
      have hp : p ≠ [] := by
        rintro rfl
        obtain ⟨u, rfl⟩ := hc
        obtain ⟨u', rfl⟩ := hd
        simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at hhead
        exact hcd hhead
      have hpw : p <+: w := (List.prefix_append p [c]).trans hc
      have hinf : s.val ++ p <:+: T := by
        have hpre : s.val ++ p <+: t.val := by
          rw [htv]
          exact (List.prefix_append_right_inj s.val).mpr hpw
        exact hpre.isInfix.trans t.property
      have hbr : IsBranching T ⟨s.val ++ p, hinf⟩ := by
        refine ⟨c, d, hcd, ⟨⟨s.val ++ p ++ [c], ?_⟩, rfl⟩, ⟨⟨s.val ++ p ++ [d], ?_⟩, rfl⟩⟩
        · have hpre : s.val ++ p ++ [c] <+: t.val := by
            rw [htv, List.append_assoc]
            exact (List.prefix_append_right_inj s.val).mpr hc
          exact hpre.isInfix.trans t.property
        · have hpre : s.val ++ p ++ [d] <+: t'.val := by
            rw [htv', List.append_assoc]
            exact (List.prefix_append_right_inj s.val).mpr hd
          exact hpre.isInfix.trans t'.property
      have hpne : p ≠ w := by
        intro h
        have hlen := hc.length_le
        rw [← h] at hlen
        simp at hlen
      exact hmax p hpw hp hpne ⟨s.val ++ p, hinf⟩ rfl (Or.inr (Or.inl hbr))
  exact ⟨Subtype.ext (by rw [htv, htv', key]), key⟩

end Cslib.Algorithms.Lean.SuffixTree
