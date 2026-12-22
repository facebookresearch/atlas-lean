/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # A right-linear grammar for binary multiples of three -/

@[expose] public section
namespace RemainderThree
open Cslib.Language

/-- **Update a remainder after one input bit.**
For a residue modulo three and a binary digit, double the residue, add the digit and take
the remainder again. This supplies the six letter transitions.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.2, p. 133, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This operation interprets the three variables of the given production table. -/
def next (q : Fin 3) (b : Bool) : Fin 3 := ⟨(2*q.val+b.toNat)%3, Nat.mod_lt _ (by decide)⟩

/-- **The three-variable binary grammar.**
Use residues 0, 1 and 2 as the nonterminals S, A and B. Reading bit $b$ from residue $q$
emits that terminal and leaves nonterminal $(2q+b)\bmod 3$. Only residue zero also has
an empty production. The start symbol is zero.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.2, p. 133, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
This gives exactly the six letter rules and the empty rule of the exercise. -/
abbrev grammar : ContextFreeGrammar Bool where
  NT := Fin 3
  initial := 0
  rules := insert ⟨0,[]⟩ (Finset.univ.image fun p : Fin 3 × Bool =>
    ⟨p.1,[Symbol.terminal p.2,Symbol.nonterminal (next p.1 p.2)]⟩)

private def finish (q : Fin 3) (w : List Bool) := w.foldl next q
private def semantics (q : Fin 3) : Language Bool := {w | finish q w = 0}

private theorem sound : IsValuation grammar semantics := by
  intro r hr w hw
  change r ∈ insert (⟨0,[]⟩ : ContextFreeRule Bool (Fin 3))
    (Finset.univ.image fun p : Fin 3 × Bool =>
      (⟨p.1,[Symbol.terminal p.2,Symbol.nonterminal (next p.1 p.2)]⟩ :
        ContextFreeRule Bool (Fin 3))) at hr
  rcases Finset.mem_insert.mp hr with rfl | h
  · have e : w = [] := hw; subst w; rfl
  · obtain ⟨⟨q,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨v₁,h₁,v₂,h₂,rfl⟩ := Language.mem_mul.mp hv
    have e : u = [b] := hu; have e' : v₂ = [] := h₂
    subst u v₂
    change finish (next q b) v₁ = 0 at h₁
    simpa [semantics,finish] using h₁

private theorem complete (w : List Bool) (q : Fin 3) (h : finish q w = 0) :
    Yields grammar [Symbol.nonterminal q] w := by
  induction w generalizing q with
  | nil =>
    change q = 0 at h; subst q
    exact yields_of_rule (g := grammar) (r := ⟨(0 : Fin 3),[]⟩) (Finset.mem_insert_self ..) .nil
  | cons b w ih =>
    apply yields_of_rule (g := grammar) (r := ⟨q,[Symbol.terminal b,Symbol.nonterminal (next q b)]⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(q,b),Finset.mem_univ _,rfl⟩)
    · exact .terminal b (ih _ h)

/-- **Terminal words of the remainder grammar.**
Interpret a binary word from left to right, doubling the current value and adding the next
bit, starting at zero. The word has a derivation from S precisely if its natural-number
value is divisible by three. Thus the empty word and leading zeroes cause no exceptions.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.2, p. 133, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The exercise asks for this language equality. Soundness and completeness use ordinary grammar
derivations, not only a check on the transition table. -/
theorem membership (w : List Bool) : w ∈ grammar.language ↔
    3 ∣ w.foldl (fun n b => 2*n+b.toNat) 0 := by
  have track (v : List Bool) (n : Nat) (q : Fin 3) (hq : q.val = n%3) :
      (finish q v).val = v.foldl (fun m b => 2*m+b.toNat) n % 3 := by
    induction v generalizing n q with
    | nil => exact hq
    | cons b v ih =>
      apply ih (2*n+b.toNat) (next q b)
      change (2*q.val+b.toNat)%3 = (2*n+b.toNat)%3; rw [hq]; omega
  have criterion : finish 0 w = 0 ↔ 3 ∣ w.foldl (fun n b => 2*n+b.toNat) 0 := by
    rw [Nat.dvd_iff_mod_eq_zero,Fin.ext_iff,track w 0 0 rfl]; rfl
  refine ⟨fun h => criterion.1 (language_le_of_valuation sound h), ?_⟩
  exact fun h => mem_language_iff_yields.mpr (complete w 0 (criterion.2 h))

end RemainderThree
