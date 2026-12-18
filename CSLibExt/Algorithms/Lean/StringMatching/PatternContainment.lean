/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import CSLibExt.Algorithms.Lean.StringMatching.AhoCorasick
import CSLibExt.Computability.Languages.Congruences.Minimality

/-! # Minimal automata for contiguous pattern containment and avoidance -/

@[expose] public section

namespace Cslib.Algorithms.Lean.StringMatching

open AhoCorasick

variable {α : Type*}

private theorem matched_prefix [DecidableEq α] (p w : List α) : stateSpec [p] w <+: p := by
  rcases stateSpec_isPrefix [p] w with h | ⟨s, hs, hp⟩
  · simp [h]
  · simpa [List.mem_singleton.mp hs] using hp

private def suffixIndex [DecidableEq α] (p w : List α) : Fin (p.length + 1) :=
  ⟨(stateSpec [p] w).length, Nat.lt_succ_of_le (matched_prefix p w).length_le⟩

private theorem suffixIndex_full [DecidableEq α] (p w : List α) :
    (suffixIndex p w).val = p.length ↔ p <:+ w := by
  constructor
  · intro h
    exact (matched_prefix p w).eq_of_length h ▸ stateSpec_isSuffix [p] w
  · intro h
    exact le_antisymm (matched_prefix p w).length_le
      (stateSpec_maximal [p] w p h ⟨p, by simp, List.prefix_refl p⟩).length_le

private theorem suffixIndex_step [DecidableEq α] (p w : List α) (a : α) :
    suffixIndex p (p.take (suffixIndex p w).val ++ [a]) = suffixIndex p (w ++ [a]) := by
  have ht := List.prefix_iff_eq_take.mp (matched_prefix p w)
  apply Fin.ext
  change (stateSpec [p] (p.take (stateSpec [p] w).length ++ [a])).length = _
  rw [← ht, stateSpec_stateSpec_append_singleton]
  rfl

/-- **An absorbing pattern matcher.** For a pattern $p$ over an alphabet with decidable
letter equality, this complete DFA starts at $0$ and uses the states $0,\ldots,|p|$.
From a state $q<|p|$ on a letter $a$, it finds the longest prefix of $p$ that is a suffix of
$p_{<q}a$, where $p_{<q}$ is the first $q$ letters of $p$, and moves to its length. The sole
accepting state $|p|$ loops on every letter. For the empty pattern the start is already accepting.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 1(c,d), printed p. 21 (PDF p. 56); Lecture 2, Exercise 4(c,e), printed p. 10 (PDF p. 33),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercises use specific binary patterns; the construction here takes an arbitrary pattern. -/
def containmentDFA [DecidableEq α] (p : List α) : DFA α (Fin (p.length + 1)) where
  start := 0
  accept := {q | q.val = p.length}
  step q a := if q.val = p.length then q else
    ⟨(stateSpec [p] (p.take q.val ++ [a])).length, by
      exact Nat.lt_succ_of_le (matched_prefix p _).length_le⟩

private theorem eval_containmentDFA [DecidableEq α] (p w : List α) :
    (containmentDFA p).eval w = if p <:+: w then Fin.last p.length else suffixIndex p w := by
  induction w using List.reverseRecOn with
  | nil =>
    by_cases hp : p = []
    · subst p; rfl
    · simp [containmentDFA, hp, suffixIndex, stateSpec]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih]
    by_cases h : p <:+: w
    · have h' : p <:+: w ++ [a] := List.infix_append_of_infix_left h
      simp [h, h', containmentDFA]
    · rw [ite_eq_right h]
      have hn : (suffixIndex p w).val ≠ p.length :=
        fun he => h ((suffixIndex_full p w).1 he).isInfix
      change (if (suffixIndex p w).val = p.length then suffixIndex p w
        else suffixIndex p (p.take (suffixIndex p w).val ++ [a])) = _
      rw [ite_eq_right hn, suffixIndex_step p w a]
      split
      · rename_i hs
        exact Fin.ext ((suffixIndex_full p _).2 ((List.infix_concat_iff.mp hs).resolve_right h))
      · rfl

/-- **The matcher recognizes containment anywhere.** For any alphabet with decidable equality,
the complete DFA for a fixed word $p$ accepts precisely the inputs having $p$ as a contiguous
factor. A match need not end at the last input letter. When $p$ is empty every input qualifies.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 1(c,d), printed p. 21 (PDF p. 56); Lecture 2, Exercise 4(c,e), printed p. 10 (PDF p. 33),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source treats particular binary words; this statement applies to all patterns. -/
theorem accepts_containmentDFA [DecidableEq α] (p : List α) :
    (containmentDFA p).accepts = {w | p <:+: w} := by
  ext w
  change ((containmentDFA p).eval w).val = p.length ↔ p <:+: w
  rw [eval_containmentDFA]
  split
  · simp_all
  · rename_i h
    exact ⟨fun he => False.elim (h ((suffixIndex_full p w).1 he).isInfix), False.elim ∘ h⟩

private theorem lower_bound {σ : Type*} [Fintype σ] (p : List α) (M : DFA α σ)
    (hM : M.accepts = {w | p <:+: w}) : p.length + 1 ≤ Fintype.card σ := by
  let reach (i : Fin (p.length + 1)) := M.eval (p.take i.val)
  have sep (i j : Fin (p.length + 1)) (hij : i < j) : reach i ≠ reach j := by
    apply Cslib.Language.eval_ne_of_distinguishable M hM
    refine ⟨p.drop j.val, fun he => ?_⟩
    have hit : p <:+: p.take j.val ++ p.drop j.val := by simp
    have hlen := (show p <:+: p.take i.val ++ p.drop j.val from he.mpr hit).length_le
    simp only [List.length_append, List.length_take, List.length_drop] at hlen
    have := i.isLt
    have := j.isLt
    change i.val < j.val at hij
    omega
  have inj : Function.Injective reach := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (sep i j h he).elim
    · exact h
    · exact (sep j i h he.symm).elim
  simpa using Fintype.card_le_of_injective reach inj

/-- **Exact state count for contiguous containment.** Fix a word $p$ over any alphabet $A$.
Among complete deterministic finite automata accepting the words of $A^*$ with a contiguous
occurrence of $p$, the minimum number of states is $|p|+1$. All states are counted, including the
start state. For $p=\varepsilon$ the minimum is one and the language is $A^*$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 1(c,d), printed p. 21 (PDF p. 56); Lecture 2, Exercise 4(c,e), printed p. 10 (PDF p. 33),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The binary exercises motivate the question; the exact count here is for a general pattern. -/
theorem isLeast_stateCount_containment (p : List α) :
    IsLeast {n : ℕ | ∃ M : DFA α (Fin n), M.accepts = {w | p <:+: w}} (p.length + 1) := by
  classical
  exact ⟨⟨containmentDFA p, accepts_containmentDFA p⟩,
    fun _ ⟨M, hM⟩ => by simpa using lower_bound p M hM⟩

/-- **Exact state count for contiguous avoidance.** For a word $p$ over any alphabet $A$,
consider the complement in $A^*$ of the words containing $p$ contiguously. The least number of
states in a complete deterministic finite automaton for this complement is $|p|+1$, counting
all states. When $p=\varepsilon$, even the empty word is rejected and one state suffices.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 1(c,d), printed p. 21 (PDF p. 56); Lecture 2, Exercise 4(c,e), printed p. 10 (PDF p. 33),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercises ask about specific binary languages; this minimum holds for every pattern. -/
theorem isLeast_stateCount_avoidance (p : List α) :
    IsLeast {n : ℕ | ∃ M : DFA α (Fin n), M.accepts = ({w | p <:+: w} : Language α)ᶜ}
      (p.length + 1) := by
  classical
  refine ⟨⟨(containmentDFA p)ᶜ, (DFA.accepts_compl _).trans
    (congrArg (fun L : Language α => Lᶜ) (accepts_containmentDFA p))⟩, ?_⟩
  rintro n ⟨M, hM⟩
  apply (isLeast_stateCount_containment p).2
  refine ⟨Mᶜ, ?_⟩
  ext w
  change (w ∉ M.accepts) ↔ p <:+: w
  rw [hM]
  exact not_not

end Cslib.Algorithms.Lean.StringMatching
