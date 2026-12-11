/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Finite.Basic

/-!
# Two nested pairs of binary runs

The exponents of the four blocks match from the outside in. Either pair may be empty.
-/

@[expose] public section

namespace Cslib.Language

/-- **Binary words with two nested pairs of runs.** The permitted words have shape
$0^i1^j0^j1^i$, with independent natural numbers $i,j$ and with `false` representing zero.

Source: Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(o), p. 19 (PDF p. 100). -/
def nestedRunLanguage : Language Bool :=
  {w | ∃ i j : ℕ, w = List.replicate i false ++ List.replicate j true ++
    List.replicate j false ++ List.replicate i true}

/-- **A two-stage grammar for matched binary runs.** Write $S$ for the start symbol and $T$
for the other nonterminal. The productions are $S\to 0S1\mid T$ and $T\to1T0\mid\varepsilon$.
The outer nonterminal and the terminal zero are both encoded by `false` in their respective types.

Source: Grammar chosen here for Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(o), p. 19 (PDF p. 100). -/
abbrev nestedRunGrammar : ContextFreeGrammar Bool where
  NT := Bool
  initial := false
  rules := {⟨false, [.terminal false, .nonterminal false, .terminal true]⟩,
    ⟨false, [.nonterminal true]⟩, ⟨true, [.terminal true, .nonterminal true, .terminal false]⟩,
    ⟨true, []⟩}

private def surround (a : Bool) (n : ℕ) (w : List Bool) :=
  List.replicate n a ++ w ++ List.replicate n (!a)

private theorem surround_succ (a : Bool) (n : ℕ) (w : List Bool) :
    surround a (n + 1) w = a :: surround a n w ++ [!a] := by
  simp only [surround, List.replicate_succ (a := a), List.replicate_succ' (a := !a),
    List.cons_append, List.append_assoc]

private theorem mem_nestedRunLanguage_iff {w : List Bool} : w ∈ nestedRunLanguage ↔
    ∃ i j, w = surround false i (surround true j []) := by
  change (∃ i j, w = _ ++ _ ++ _ ++ _) ↔ _
  simp [surround, List.append_assoc]

private def runVal : Bool → Language Bool
  | false => nestedRunLanguage
  | true => {w | ∃ j, w = surround true j []}

private theorem wrap_mem (a : Bool) {w : List Bool} (hw : w ∈ runVal a) :
    a :: w ++ [!a] ∈ runVal a := by
  cases a with
  | false =>
    obtain ⟨i, j, rfl⟩ := mem_nestedRunLanguage_iff.mp hw
    exact mem_nestedRunLanguage_iff.mpr ⟨i + 1, j, (surround_succ ..).symm⟩
  | true =>
    obtain ⟨j, rfl⟩ := hw
    exact ⟨j + 1, (surround_succ ..).symm⟩

private theorem eval_wrap (a : Bool) :
    evalForm runVal [.terminal a, .nonterminal a, .terminal (!a)] ≤ runVal a := by
  intro w hw
  change w ∈ ({[a]} : Language Bool) * (runVal a * ({[!a]} * 1)) at hw
  rw [mul_one] at hw
  obtain ⟨_, rfl, _, h, rfl⟩ := Language.mem_mul.mp hw
  obtain ⟨_, hu, _, rfl, rfl⟩ := Language.mem_mul.mp h
  exact wrap_mem a hu

private theorem runVal_sound : IsValuation nestedRunGrammar runVal := by
  intro r hr
  simp only [nestedRunGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact eval_wrap false
  · simp only [evalForm_cons, evalForm_nil, evalSymbol_nonterminal, mul_one]
    rintro w ⟨j, rfl⟩
    exact mem_nestedRunLanguage_iff.mpr ⟨0, j, by simp [surround]⟩
  · exact eval_wrap true
  · rintro w (rfl : w = [])
    exact ⟨0, rfl⟩

private theorem yields_surround (a : Bool) {w : List Bool}
    (hw : Yields nestedRunGrammar [.nonterminal a] w) (n : ℕ) :
    Yields nestedRunGrammar [.nonterminal a] (surround a n w) := by
  induction n with
  | zero => simpa [surround] using hw
  | succ n ih =>
    have hr : ⟨a, [.terminal a, .nonterminal a, .terminal (!a)]⟩ ∈ nestedRunGrammar.rules := by
      cases a <;> decide
    rw [surround_succ]
    exact yields_of_rule hr (.terminal a (ih.append (.terminal (!a) .nil)))

/-- **Exact language of the nested-run grammar.** A word is generated precisely if it consists
of $i$ zeros, $j$ ones, $j$ zeros, then $i$ ones for some $i,j\ge 0$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Exercise 1(o), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise specifies the nested four-block language and asks for a grammar. The two-stage
grammar is defined here; both inclusions in its language equation are proved here. -/
theorem nestedRunGrammar_language : nestedRunGrammar.language = nestedRunLanguage := by
  refine le_antisymm (language_le_of_valuation runVal_sound) ?_
  intro w hw
  obtain ⟨i, j, rfl⟩ := mem_nestedRunLanguage_iff.mp hw
  have he : Yields nestedRunGrammar [.nonterminal true] [] :=
    yields_of_rule (g := nestedRunGrammar) (r := ⟨true, []⟩) (by decide) .nil
  have ht := yields_surround true he j
  have hs : Yields nestedRunGrammar [.nonterminal false] (surround true j []) :=
    yields_of_rule (g := nestedRunGrammar) (r := ⟨false, [.nonterminal true]⟩) (by decide) ht
  exact mem_language_iff_yields.mpr (yields_surround false hs i)

/-- **Matched inner and outer runs are context-free.** There is a context-free grammar
whose terminal language consists precisely of the binary strings $0^i1^j0^j1^i$, $i,j\ge 0$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 5, Exercise 1(o), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a grammar for the binary four-block language. Its context-freeness is
proved here using the explicit grammar. -/
theorem nestedRunLanguage_isContextFree : nestedRunLanguage.IsContextFree :=
  ⟨nestedRunGrammar, nestedRunGrammar_language⟩

private theorem two_runs_mem (m n : ℕ) :
    List.replicate m false ++ List.replicate n true ∈ nestedRunLanguage ↔ m = n := by
  constructor
  · rintro ⟨i, j, h⟩
    have hz := congrArg (List.count false) h
    have ho := congrArg (List.count true) h
    simp only [List.count_append, List.count_replicate] at hz ho
    simp at hz ho
    omega
  · rintro rfl
    exact ⟨m, 0, by simp⟩

/-- **Matched inner and outer runs are not regular.** No finite-state deterministic automaton
recognizes exactly the binary words $0^i1^j0^j1^i$ with $i,j\ge 0$.

Source: Additional result for the language specified by Jeff Erickson,
[*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 5, “Context-Free Languages and Grammars”, Exercise 1(o), p. 19 (PDF p. 100);
that exercise asks for a grammar. -/
theorem nestedRunLanguage_not_isRegular : ¬ nestedRunLanguage.IsRegular := by
  let zeros (n : ℕ) := List.replicate n false
  have hinj : Function.Injective (nestedRunLanguage.leftQuotient ∘ zeros) := by
    intro m n h
    have hm := (two_runs_mem m m).mpr rfl
    change List.replicate m true ∈ nestedRunLanguage.leftQuotient (zeros m) at hm
    change nestedRunLanguage.leftQuotient (zeros m) = nestedRunLanguage.leftQuotient (zeros n) at h
    rw [h] at hm
    exact ((two_runs_mem n m).mp hm).symm
  intro hreg
  exact hreg.finite_range_leftQuotient.not_infinite
    ((Set.infinite_range_of_injective hinj).mono (Set.range_comp_subset_range ..))

end Cslib.Language
