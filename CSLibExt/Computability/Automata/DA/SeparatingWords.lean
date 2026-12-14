/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Bounds.Defs
import CSLibExt.Computability.Languages.Finite
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Separating words by finite automata

A deterministic finite automaton separates two words when it accepts exactly one of them. For
distinct words $w \ne x$, `Cslib.SeparatingWordsWanted.sep w x` is the least number of states of
an automaton that accepts $w$ and rejects $x$, and `Cslib.SeparatingWords.worstCaseSep n` is the
largest such number over pairs of distinct binary words of length $n$. `Separates` and `sep` keep
the full names under which they were first stated.

## Main definitions

* `Cslib.SeparatingWordsWanted.Separates`: an automaton accepts exactly one of two words.
* `Cslib.SeparatingWordsWanted.sep`: the least number of states of an automaton that accepts one
  word and rejects another.
* `Cslib.SeparatingWords.worstCaseSep`: the worst case $S(n)$ of `sep` over distinct binary words
  of length $n$.

## References

* [E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson,
  *Remarks on separating words*][demaine2011separating]
-/

universe u v

@[expose] public section

namespace Cslib.SeparatingWordsWanted

/-- An automaton separates two words when it accepts exactly one of them. -/
def Separates {α : Type u} {Q : Type v} (M : DFA α Q) (w x : List α) : Prop :=
  (w ∈ M.accepts ∧ x ∉ M.accepts) ∨ (x ∈ M.accepts ∧ w ∉ M.accepts)

end Cslib.SeparatingWordsWanted

end

public section

namespace Cslib.SeparatingWordsWanted

/-- Two distinct words are separated by an automaton on some `Fin n`: one accepting exactly the
first word, reindexed to `Fin n`. -/
private theorem exists_dfa_fin_accepts_not_accepts {α : Type u} {w x : List α} (hne : w ≠ x) :
    ∃ n, ∃ M : DFA α (Fin n), w ∈ M.accepts ∧ x ∉ M.accepts := by
  obtain ⟨σ, _, M, hM⟩ := Cslib.Language.IsRegular.singleton_word w
  refine ⟨Fintype.card σ, DFA.reindex (Fintype.equivFin σ) M, ?_, ?_⟩ <;>
    rw [DFA.accepts_reindex, hM]
  · exact Set.mem_singleton w
  · exact fun hx => hne (Set.mem_singleton_iff.mp hx).symm

open Classical in
/-- For distinct words over a finite nonempty alphabet, `sep(w, x)` is the least
number of states of a DFA accepting `w` and rejecting `x`. The returned number
is attained by an automaton on `Fin n` and is no greater than the state count
of any such finite-state automaton. A DFA's initial state witnesses nonemptiness
of its state type; its transition function is total, and acceptance means that
the final state after reading the word belongs to its accepting-state set.
The construction uses neither the finiteness nor the nonemptiness of the alphabet;
the statement keeps both assumptions from the page.

Source: E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson,
"Remarks on separating words", DCFS 2011, LNCS 6808, pp. 147–157,
Section 1, doi:10.1007/978-3-642-22600-7_12, arXiv:1103.4513v1. -/
public noncomputable def sep {α : Type u} [_hfin : Fintype α] [_hnonempty : Nonempty α]
    (w x : List α) (hne : w ≠ x) :
    {n : ℕ //
      (∃ M : DFA α (Fin n), w ∈ M.accepts ∧ x ∉ M.accepts) ∧
      ∀ (Q : Type v) [Fintype Q] (M : DFA α Q),
        w ∈ M.accepts → x ∉ M.accepts → n ≤ Fintype.card Q} :=
  have h := exists_dfa_fin_accepts_not_accepts hne
  ⟨Nat.find h, Nat.find_spec h, fun Q _ M hw hx =>
    Nat.find_min' h ⟨DFA.reindex (Fintype.equivFin Q) M, by rwa [DFA.accepts_reindex],
      by rwa [DFA.accepts_reindex]⟩⟩

end Cslib.SeparatingWordsWanted

namespace Cslib.SeparatingWords

open Cslib.SeparatingWordsWanted

/-- **Worst-case separation of equal-length words.** Let $n \ge 1$ be a natural number, and let
$P_n$ be the set of ordered pairs $(w, x)$ of distinct words $w \ne x$ of length $n$ over the
binary alphabet $\{0, 1\}$. For $(w, x) \in P_n$, let $\operatorname{sep}(w, x)$ be the least
number of states of a deterministic finite automaton over $\{0, 1\}$ that accepts $w$ and rejects
$x$, where an automaton has a finite nonempty set of states and a complete transition function.
Then $P_n$ is finite and nonempty, and the returned number $S(n)$ is the largest value of
$\operatorname{sep}(w, x)$ over $(w, x) \in P_n$. Equivalently, $S(n)$ is the least $m$ such that,
for every $(w, x) \in P_n$, some such automaton with at most $m$ states accepts $w$ and rejects
$x$.

Source: [E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating words*
(§1, p. 3; §2, p. 3)][demaine2011separating], which defines $S(n)$ as the largest
$\operatorname{sep}(w, x)$ over distinct words $w \ne x$ of length $n$ (§1) and writes $S_k(n)$
for it over an alphabet of $k$ letters (§2), here with $k = 2$. The finiteness and nonemptiness of
$P_n$ and the characterization of $S(n)$ as a least number of states are derived here. -/
public noncomputable def worstCaseSep (n : ℕ) (hn : 1 ≤ n) :
    {m : ℕ //
      {p : List (Fin 2) × List (Fin 2) | p.1 ≠ p.2 ∧ p.1.length = n ∧ p.2.length = n}.Finite ∧
      {p : List (Fin 2) × List (Fin 2) | p.1 ≠ p.2 ∧ p.1.length = n ∧ p.2.length = n}.Nonempty ∧
      IsGreatest {s : ℕ | ∃ (w x : List (Fin 2)) (hwx : w ≠ x),
        w.length = n ∧ x.length = n ∧ (sep.{0, 0} w x hwx).1 = s} m ∧
      IsLeast {k : ℕ | ∀ w x : List (Fin 2), w ≠ x → w.length = n → x.length = n →
        ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Fin 2) Q),
          Fintype.card Q ≤ k ∧ w ∈ M.accepts ∧ x ∉ M.accepts} m} :=
  have hP : {p : List (Fin 2) × List (Fin 2) |
      p.1 ≠ p.2 ∧ p.1.length = n ∧ p.2.length = n}.Finite :=
    ((List.finite_length_eq (Fin 2) n).prod (List.finite_length_eq (Fin 2) n)).subset
      fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have hPne : {p : List (Fin 2) × List (Fin 2) |
      p.1 ≠ p.2 ∧ p.1.length = n ∧ p.2.length = n}.Nonempty := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨(List.replicate (k + 1) 0, List.replicate (k + 1) 1), by simp [List.replicate_succ]⟩
  have hSfin : {s : ℕ | ∃ (w x : List (Fin 2)) (hwx : w ≠ x),
      w.length = n ∧ x.length = n ∧ (sep.{0, 0} w x hwx).1 = s}.Finite := by
    classical
    refine (hP.image fun p => if h : p.1 ≠ p.2 then (sep.{0, 0} p.1 p.2 h).1 else 0).subset ?_
    rintro _ ⟨w, x, hwx, hw, hx, rfl⟩
    exact ⟨(w, x), ⟨hwx, hw, hx⟩, by simp [hwx]⟩
  have hSne : {s : ℕ | ∃ (w x : List (Fin 2)) (hwx : w ≠ x),
      w.length = n ∧ x.length = n ∧ (sep.{0, 0} w x hwx).1 = s}.Nonempty := by
    obtain ⟨⟨w, x⟩, hwx, hw, hx⟩ := hPne
    exact ⟨_, w, x, hwx, hw, hx, rfl⟩
  have hgreat := Set.Nonempty.isGreatest_csSup hSne hSfin
  ⟨_, hP, hPne, hgreat, by
    refine ⟨fun w x hwx hw hx => ?_, fun k hk => ?_⟩
    · obtain ⟨⟨M, hMw, hMx⟩, -⟩ := (sep.{0, 0} w x hwx).2
      exact ⟨_, inferInstance, M, (Fintype.card_fin _).trans_le
        (hgreat.2 ⟨w, x, hwx, hw, hx, rfl⟩), hMw, hMx⟩
    · obtain ⟨w, x, hwx, hw, hx, hs⟩ := hgreat.1
      obtain ⟨Q, _, M, hcard, hMw, hMx⟩ := hk w x hwx hw hx
      exact hs ▸ ((sep.{0, 0} w x hwx).2.2 Q M hMw hMx).trans hcard⟩

end Cslib.SeparatingWords

end
