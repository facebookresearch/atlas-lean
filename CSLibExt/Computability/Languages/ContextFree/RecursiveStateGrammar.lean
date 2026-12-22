/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields
import Mathlib.Tactic

/-! # Recursive transition networks as context-free grammars -/

@[expose] public section
namespace ReturnGrammar
open Cslib.Language

/-- **Instruction labels for recursive control flow.**
A read consumes its terminal, a silent jump consumes nothing, and a call enters another
location while saving its continuation. Returning removes the active location. A rule is
paired with its source location, so several instructions may be enabled at one location.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, Lemma 5.6, pp. 12–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Module entries and
exits are represented by their global control locations here. -/
inductive Edge (A Q : Type*) where
  | read (a : A) (target : Q) | jump (target : Q) | call (entry cont : Q) | ret
  deriving DecidableEq

/-- **Sentential form implementing an instruction.**
A read emits its letter then goes to its target; a jump emits only a target variable, a call
emits two variables in execution order, and a return emits no symbols.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, Lemma 5.6, pp. 12–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This gives the
right sides in the state-variable construction. -/
def output {A Q} : Edge A Q → List (Symbol A Q)
  | .read a t => [.terminal a,.nonterminal t]
  | .jump t => [.nonterminal t]
  | .call e t => [.nonterminal e,.nonterminal t]
  | .ret => []

/-- **Grammar with one nonterminal per location.**
From a finite list of labeled instructions and a start location, give every instruction one
production. A call emits its entry and continuation variables in that order. A return has
empty right side. Duplicate identical instructions do not alter the rule set.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, Lemma 5.6, pp. 12–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These are the four
production forms in the proof of Lemma 5.6. -/
abbrev grammar {A : Type*} {Q : Type} [DecidableEq A] [DecidableEq Q]
    (edges : List (Q × Edge A Q)) (s : Q) : ContextFreeGrammar A where
  NT := Q
  initial := s
  rules := (edges.map fun (q,i) => (⟨q,output i⟩ : ContextFreeRule A Q)).toFinset

/-- **Finite accepting executions with pending continuations.**
The first list entry is active and the rest are pending return locations. A call replaces
the active entry by a callee followed by its continuation. A return pops the active entry.
Reads consume exactly their indicated letters. The empty stack can complete only on empty input.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, Lemma 5.6, pp. 12–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This presents the
lecture's stack transitions backwards from successful termination. -/
inductive Runs {A Q : Type*} (es : List (Q × Edge A Q)) : List Q → List A → Prop
  | done : Runs es [] []
  | read {q a t k w} : (q,.read a t) ∈ es → Runs es (t::k) w → Runs es (q::k) (a::w)
  | jump {q t k w} : (q,.jump t) ∈ es → Runs es (t::k) w → Runs es (q::k) w
  | call {q e t k w} : (q,.call e t) ∈ es → Runs es (e::t::k) w → Runs es (q::k) w
  | ret {q k w} : (q,.ret) ∈ es → Runs es k w → Runs es (q::k) w

private theorem joined {A Q} {es : List (Q × Edge A Q)} {k l : List Q} {u v : List A}
    (h : Runs es k u) (j : Runs es l v) : Runs es (k++l) (u++v) := by
  induction h with
  | done => exact j
  | read m _ ih => exact .read m ih
  | jump m _ ih => exact .jump m ih
  | call m _ ih => exact .call m ih
  | ret m _ ih => exact .ret m ih

/-- **The generated language equals the words with terminating runs.**
For decidable equality of letters and control locations, a finite instruction list and an
initial location, the native CFG derives exactly the words for which the recursive machine
returns from its initial invocation after consuming the whole input. Infinite silent or
recursive runs are not evidence of acceptance.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.7, Lemma 5.6, pp. 12–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This proves the two
directions of the state-variable grammar construction. -/
theorem correctness {A : Type*} {Q : Type} [DecidableEq A] [DecidableEq Q]
    (es : List (Q × Edge A Q)) (s : Q) (w : List A) :
    w ∈ (grammar es s).language ↔ Runs es [s] w := by
  let g := grammar es s
  have mem (q : Q) (e : Edge A Q) (h : (q,e) ∈ es) :
      (⟨q,output e⟩ : ContextFreeRule A Q) ∈ g.rules := by
    change _ ∈ (es.map _).toFinset; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)
  have deriv {k u} (r : Runs es k u) : Yields g (k.map Symbol.nonterminal) u := by
    induction r with
    | done => exact .nil
    | @read q a t k w h _ ih =>
      obtain ⟨v,z,rfl,ht,hk⟩ :=
        Yields.append_inv (g := g) (u := [.nonterminal t]) (v := k.map Symbol.nonterminal) ih
      exact .nonterminal (mem _ _ h) (.terminal _ ht) hk
    | @jump q t k w h _ ih =>
      obtain ⟨v,z,rfl,ht,hk⟩ :=
        Yields.append_inv (g := g) (u := [.nonterminal t]) (v := k.map Symbol.nonterminal) ih
      exact .nonterminal (mem _ _ h) ht hk
    | @call q e t k w h _ ih =>
      obtain ⟨v,z,rfl,ht,hk⟩ :=
        Yields.append_inv (g := g) (u := [.nonterminal e,.nonterminal t])
          (v := k.map Symbol.nonterminal) ih
      exact .nonterminal (mem _ _ h) ht hk
    | ret h _ ih => exact .nonterminal (mem _ _ h) .nil ih
  have val : IsValuation g (fun q => {v | Runs es [q] v}) := by
    intro rule hr u hu
    obtain ⟨⟨q,e⟩,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hr); subst rule
    cases e with
    | ret => have h : u = [] := hu; subst u; exact .ret he .done
    | jump t =>
      obtain ⟨v,hv,z,hz,rfl⟩ := Language.mem_mul.mp hu; have h : z = [] := hz
      simpa [h] using Runs.jump (k := []) he hv
    | read a t =>
      obtain ⟨v,hv,z,hz,rfl⟩ := Language.mem_mul.mp hu; have h : v = [a] := hv
      obtain ⟨x,hx,y,hy,rfl⟩ := Language.mem_mul.mp hz; have h' : y = [] := hy
      simpa [h,h'] using Runs.read (k := []) he hx
    | call a t =>
      obtain ⟨v,hv,z,hz,rfl⟩ := Language.mem_mul.mp hu
      obtain ⟨x,hx,y,hy,rfl⟩ := Language.mem_mul.mp hz; have h' : y = [] := hy
      simpa [h'] using Runs.call (k := []) he (joined hv hx)
  exact ⟨fun h => language_le_of_valuation val h,fun r => mem_language_iff_yields.mpr (deriv r)⟩

end ReturnGrammar
