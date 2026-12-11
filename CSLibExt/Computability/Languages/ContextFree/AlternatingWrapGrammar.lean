/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields
import Mathlib.Tactic

/-! # Mutually alternating grammar wrappers -/

@[expose] public section
namespace AlternatingWrap
open Cslib.Language

private def block (b : Bool) (n : Nat) := (List.replicate n [b,!b]).flatten
private theorem wrap (b : Bool) (n : Nat) : b :: (block (!b) n ++ [!b]) = block b (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [block,List.replicate_succ] using congrArg (fun w => b :: (!b) :: w) ih

/-- **The wrapping production of one variable.**
Variable $b$ produces a terminal $b$, the opposite variable and the opposite terminal.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.3.2, Lemma 5.4, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
nonempty alternative in each of the two rules. -/
def rule (b : Bool) : ContextFreeRule Bool Bool :=
  ⟨b,[.terminal b,.nonterminal (!b),.terminal (!b)]⟩

/-- **Two alternating wrappers and an empty production for each variable.**
Choose the start variable by a bit. Each variable $b$ either erases or emits $b$, invokes
the other variable, and emits the opposite bit. Both start choices use the same four rules.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.3.2, Lemma 5.4, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. False denotes S and
true denotes A in the displayed mutual grammar. -/
abbrev grammar (start : Bool) : ContextFreeGrammar Bool where
  NT := Bool
  initial := start
  rules := {⟨false,[]⟩,⟨true,[]⟩,rule false,rule true}

private def lang (b : Bool) : Language Bool := Set.range (block b)

private theorem wraps {b : Bool} {w : List Bool}
    (h : w ∈ evalForm lang (rule b).output) : w ∈ lang b := by
  obtain ⟨a,ha,y,hy,rfl⟩ := Language.mem_mul.mp h
  obtain ⟨u,hu,z,hz,rfl⟩ := Language.mem_mul.mp hy
  obtain ⟨c,hc,e,he,rfl⟩ := Language.mem_mul.mp hz
  have e₁ : a = [b] := ha; have e₂ : c = [!b] := hc; have e₃ : e = [] := he
  obtain ⟨n,hn⟩ := hu; subst a c e u
  exact ⟨n+1,by simpa using (wrap b n).symm⟩

private theorem sound (s : Bool) : IsValuation (grammar s) lang := by
  intro r hr w hw
  change r ∈ ({⟨false,[]⟩,⟨true,[]⟩,rule false,rule true} :
    Finset (ContextFreeRule Bool Bool)) at hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · have h : w = [] := hw; exact ⟨0,h.symm⟩
  · have h : w = [] := hw; exact ⟨0,h.symm⟩
  · exact wraps hw
  · exact wraps hw

private theorem complete (s : Bool) (n : Nat) (b : Bool) :
    Yields (grammar s) [.nonterminal b] (block b n) := by
  induction n generalizing b with
  | zero =>
    apply yields_of_rule (g := grammar s) (r := (⟨b,[]⟩ : ContextFreeRule Bool Bool))
    · cases b <;> cases s <;> decide
    · exact .nil
  | succ n ih =>
    rw [←wrap]
    apply yields_of_rule (g := grammar s) (r := rule b)
    · cases b <;> cases s <;> decide
    · exact .terminal b ((ih (!b)).append (Yields.terminal (!b) Yields.nil))

/-- **Both nonterminal languages are exact alternating-pair stars.**
With start bit $b$, the derivable words are precisely repetitions of $b$ followed by its
opposite. The repetition count is any natural number. Thus starting at S gives the star of
01 and starting at A gives the star of 10.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.3.2, Lemma 5.4, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The simultaneous
characterization proves the lemma for both starting variables. -/
theorem membership (b : Bool) (w : List Bool) : w ∈ (grammar b).language ↔
    ∃ n : Nat, w = (List.replicate n [b,!b]).flatten := by
  constructor
  · intro h; obtain ⟨n,hn⟩ := language_le_of_valuation (sound b) h; exact ⟨n,hn.symm⟩
  · rintro ⟨n,rfl⟩; exact mem_language_iff_yields.mpr (complete b n b)

end AlternatingWrap
