/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Basic

/-! # Independent expansions in the positive two-block grammar -/

@[expose] public section

namespace IndependentBlocks

open Cslib.Language

local notation "S" => Symbol.nonterminal (T := Bool) (none : Option Bool)
local notation "V" b => Symbol.nonterminal (T := Bool) (some b)
local notation "T" b => Symbol.terminal (N := Option Bool) b

/-- **The five productions for two nonempty homogeneous blocks.**
The start symbol expands to a left and a right variable. Each variable emits its own bit and
either stops or leaves another copy of itself. Neither can disappear silently. We encode the
left bit by false and the right bit by true; the start variable has neither tag.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.1, pp. 91–93, displays the five rules, a derivation and its parse tree.
The bits used here stand for the two terminal letters in those rules. -/
abbrev grammar : ContextFreeGrammar Bool where
  NT := Option Bool
  initial := none
  rules := {⟨none,[V false,V true]⟩, ⟨some false,[T false]⟩, ⟨some false,[T false,V false]⟩,
    ⟨some true,[T true]⟩, ⟨some true,[T true,V true]⟩}

/-- **Sentential form at a cut in an expansion schedule.**
A schedule letter specifies which branch emits its next terminal, not which terminal position
is read in the finished word. Place the emitted left letters before the emitted right letters.
Retain each variable at the end of its own block exactly while its side has pending events.
For a schedule containing both sides, the initial cut is the pair of start-production children.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.1, pp. 91–93, permits rewriting either variable and displays an interleaving
on p. 92. The prefix/suffix schedule notation here describes those steps for arbitrary lengths. -/
def snapshot (past future : List Bool) : List (Symbol Bool (Option Bool)) :=
  (List.replicate (past.count false) (T false) ++ (if false ∈ future then [V false] else [])) ++
  (List.replicate (past.count true) (T true) ++ (if true ∈ future then [V true] else []))

private def side (b : Bool) (n : ℕ) (pending : Bool) : List (Symbol Bool (Option Bool)) :=
  List.replicate n (T b) ++ if pending then [V b] else []

private theorem advance (b : Bool) (n : ℕ) (again : Bool) :
    grammar.Produces (side b n true) (side b (n+1) again) := by
  let r : ContextFreeRule Bool (Option Bool) := ⟨some b, if again then [T b,V b] else [T b]⟩
  have hr : r ∈ grammar.rules := by cases b <;> cases again <;> decide
  have hp : grammar.Produces [V b] r.output := ⟨r,hr,ContextFreeRule.Rewrites.input_output⟩
  have he := hp.append_left (List.replicate n (T b))
  cases again <;> simpa [side,r,List.replicate_succ',List.append_assoc] using he

/-- **One scheduled event is one actual context-free rewrite.**
Move the next bit of a schedule from its future to its past. Exactly one use of a grammar rule
realizes this move: repeat the variable if a later event still needs it, or use its terminal
rule on the last event for that side. This allows arbitrary interleaving of the two branches.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.1, pp. 91–93, specifies the substitutions, including rewrites in the middle
of a sentential form. Here the interleaving is checked with the native one-step relation. -/
theorem scheduled_step (past : List Bool) (b : Bool) (future : List Bool) :
    grammar.Produces (snapshot past (b::future)) (snapshot (past ++ [b]) future) := by
  cases b with
  | false =>
    have he := (advance false (past.count false) (decide (false ∈ future))).append_right
      (side true (past.count true) (decide (true ∈ future)))
    simpa [snapshot,side] using he
  | true =>
    have he := (advance true (past.count true) (decide (true ∈ future))).append_left
      (side false (past.count false) (decide (false ∈ future)))
    simpa [snapshot,side] using he

/-- **Every interleaving reaches its prescribed intermediate form.**
Split a finite schedule into a past and a future, requiring that both kinds of events occur
somewhere in the whole schedule. From the grammar's start symbol one can reach the cut's
sentential form. In particular the terminal yield groups all left events first, even when
several right events have been scheduled before any left event.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.1, pp. 91–93, works through interleaved rewrites on the way to a word of
four left and two right letters. This statement verifies the intermediate forms for every order. -/
theorem scheduled_run (past future : List Bool) (h₀ : false ∈ past ++ future)
    (h₁ : true ∈ past ++ future) : grammar.Generates (snapshot past future) := by
  have walk (p u v : List Bool) :
      grammar.Derives (snapshot p (u++v)) (snapshot (p++u) v) := by
    induction u generalizing p with
    | nil => simpa only [List.nil_append,List.append_nil] using
        (Relation.ReflTransGen.refl : grammar.Derives (snapshot p v) (snapshot p v))
    | cons c u ih =>
      simpa [List.append_assoc] using
        (scheduled_step p c (u++v)).trans_derives (ih (p++[c]))
  have he : grammar.Produces [S] [V false,V true] :=
    ⟨⟨none,[V false,V true]⟩,by decide,ContextFreeRule.Rewrites.input_output⟩
  have hinit : snapshot [] (past++future) = [V false,V true] := by simp [snapshot,h₀,h₁]
  have hw := walk [] past future
  rw [hinit,List.nil_append] at hw
  exact he.trans_derives hw

private def pos (b : Bool) : Language Bool := {w | ∃ n, w = List.replicate (n+1) b}
private def val : Option Bool → Language Bool
  | none => pos false * pos true
  | some b => pos b

private theorem singleton_pos (b : Bool) : ({[b]} : Language Bool) ≤ pos b := by
  rintro _ rfl; exact ⟨0,rfl⟩

private theorem cons_pos (b : Bool) : ({[b]} : Language Bool) * pos b ≤ pos b := by
  intro w hw
  obtain ⟨u,hu,v,⟨n,rfl⟩,rfl⟩ := Language.mem_mul.mp hw
  obtain rfl : u = [b] := hu
  exact ⟨n+1,by rw [List.replicate_succ (n := n+1)]; rfl⟩

private theorem soundV : IsValuation grammar val := by
  intro r hr
  change r ∈ ({_,_,_,_,_} : Finset (ContextFreeRule Bool (Option Bool))) at hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [evalForm_cons,evalForm_nil,
    evalSymbol_terminal,evalSymbol_nonterminal,mul_one,val]
  · exact le_rfl
  · exact singleton_pos _
  · exact cons_pos _
  · exact singleton_pos _
  · exact cons_pos _

/-- **The grammar generates exactly two positive blocks in order.**
A terminal word is generated if and only if it consists of a positive number of false letters
and then a positive number of true letters. There is no equality or inequality constraint
between the two lengths. Interleaved expansion affects the sentential forms but not this order.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.1, pp. 91–93, gives this exact language for the five displayed productions.
Positive lengths are written as successors so that absence of either block is excluded. -/
theorem language_exact (w : List Bool) : w ∈ grammar.language ↔
    ∃ i j : ℕ, w = List.replicate (i+1) false ++ List.replicate (j+1) true := by
  constructor
  · intro hw
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,he⟩ := Language.mem_mul.mp (language_le_of_valuation soundV hw)
    exact ⟨i,j,he.symm⟩
  · rintro ⟨i,j,rfl⟩
    let w := List.replicate (i+1) false ++ List.replicate (j+1) true
    have hw := scheduled_run w [] (by simp [w]) (by simp [w])
    have h₀ : List.count false (List.replicate (j+1) true) = 0 :=
      List.count_eq_zero_of_not_mem (by simp)
    have h₁ : List.count true (List.replicate (i+1) false) = 0 :=
      List.count_eq_zero_of_not_mem (by simp)
    simpa [snapshot,w,h₀,h₁,ContextFreeGrammar.Generates] using hw

end IndependentBlocks
