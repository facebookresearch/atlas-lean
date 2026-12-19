/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases

/-! # A right-linear grammar tracing the first occurrence of 101 -/

@[expose] public section

namespace SubstringTrace

local notation "T" => Symbol.terminal
local notation "N" => Symbol.nonterminal

/-- **Four-state substring detector.**
On the binary alphabet, states zero, one and two track the longest suffix matching a proper
prefix of $101$ while no match has been found. State three records a completed match and then
loops on either bit. Start at zero; only three accepts. False denotes the zero bit.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.2.2, pp. 28–29 and §3.3.1, p. 102. The four source states are numbered
from zero in the order of prefix lengths, with the completed match last. -/
def detector : DFA Bool (Fin 4) where
  start := 0
  accept := {3}
  step q b := if b then ![1,1,3,3] q else ![0,2,0,3] q

/-- **The nine productions tracing the substring detector.**
Use four nonterminals representing states $0,1,2,3$, with start variable zero. Every labelled
transition emits that bit and leaves the destination as the only remaining nonterminal. Only
the matched state three has an additional empty rule. It can therefore emit the entire suffix
before erasing, not just stop at the first match.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.3.1, pp. 102–103, displays the grammar and sample traces for substring $101$
after Theorem 3.3.1. We retain its complete rule table in ordinary grammar semantics. -/
abbrev grammar : ContextFreeGrammar Bool where
  NT := Fin 4
  initial := 0
  rules := {⟨0,[T false,N 0]⟩,⟨0,[T true,N 1]⟩,⟨1,[T false,N 2]⟩,⟨1,[T true,N 1]⟩,
    ⟨2,[T false,N 0]⟩,⟨2,[T true,N 3]⟩,⟨3,[T false,N 3]⟩,⟨3,[T true,N 3]⟩,⟨3,[]⟩}

private abbrev emit (w : List Bool) : List (Symbol Bool (Fin 4)) := w.map Symbol.terminal
private abbrev live (w : List Bool) := emit w ++ [N (detector.eval w)]

private theorem step_rule (q : Fin 4) (b : Bool) :
    (⟨q,[T b,N (detector.step q b)]⟩ : ContextFreeRule Bool (Fin 4)) ∈ grammar.rules := by
  decide +revert

private theorem forms_rule (r : ContextFreeRule Bool (Fin 4)) (h : r ∈ grammar.rules) :
    (r.input = 3 ∧ r.output = []) ∨ ∃ b, r.output = [T b,N (detector.step r.input b)] := by
  have allRules : ∀ r ∈ grammar.rules, (r.input = 3 ∧ r.output = []) ∨
      ∃ b : Bool, r.output = [T b,N (detector.step r.input b)] := by decide
  exact allRules r h

private theorem fromPrefix (w : List Bool) (q : Fin 4) {r : ContextFreeRule Bool (Fin 4)}
    {u} (h : r.Rewrites (emit w ++ [N q]) u) : r.input = q ∧ u = emit w ++ r.output := by
  induction w generalizing u with
  | nil =>
    cases h with
    | head => simp
    | cons x hs => simpa using hs.nonterminal_input_mem
  | cons b w ih =>
    cases h with
    | cons x hs => obtain ⟨he,rfl⟩ := ih hs; exact ⟨he,rfl⟩

private theorem liveStep (w : List Bool) (b : Bool) :
    grammar.Produces (live w) (live (w++[b])) := by
  have h : grammar.Produces [N (detector.eval w)] [T b,N (detector.step (detector.eval w) b)] :=
    ⟨_,step_rule _ _,ContextFreeRule.Rewrites.input_output⟩
  simpa [live, emit, List.append_assoc] using h.append_left (emit w)

private theorem liveDerives (w : List Bool) : grammar.Derives [N (0 : Fin 4)] (live w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => exact ih.trans_produces (liveStep w b)

private theorem finish (w : List Bool) (ha : detector.eval w = 3) :
    grammar.Produces (live w) (emit w) := by
  have h : grammar.Produces [N (3 : Fin 4)] [] :=
    ⟨⟨3,[]⟩, by decide, ContextFreeRule.Rewrites.input_output⟩
  simpa [live,ha] using h.append_left (emit w)

/-- **Every reachable form is a traced prefix or a completed accepted word.**
In the nine-rule binary grammar, an arbitrary sentential form is derivable from the start if
and only if it is a terminal prefix followed by its precise detector state, or consists only
of terminals and their word ends in state three. The classification covers all rewrite orders,
including the initial empty prefix and any suffix read after the first match.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.3, pp. 101–102 and §3.3.1, pp. 102–103, displays the prefix/state derivation
and concrete accepted and rejected traces. The iff here rules out all other reachable forms. -/
theorem reachable_iff (u : List (Symbol Bool (Fin 4))) : grammar.Derives [N (0 : Fin 4)] u ↔
    (∃ w : List Bool, u = w.map T ++ [N (detector.eval w)]) ∨
      ∃ w : List Bool, detector.eval w = 3 ∧ u = w.map T := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl ⟨[],rfl⟩
    | tail _ hs ih =>
      obtain ⟨r,hr,hrew⟩ := hs
      rcases ih with ⟨w,rfl⟩ | ⟨w,_,rfl⟩
      · obtain ⟨hq,hu⟩ := fromPrefix w _ hrew
        rcases forms_rule r hr with ⟨hacc,hout⟩ | ⟨b,hout⟩
        · exact Or.inr ⟨w,hq.symm.trans hacc,by simpa [hout] using hu⟩
        · exact Or.inl ⟨w++[b],by simpa [emit, hout, hq,List.append_assoc] using hu⟩
      · have := hrew.nonterminal_input_mem
        simp at this
  · rintro (⟨w,rfl⟩ | ⟨w,hw,rfl⟩)
    · exact liveDerives w
    · exact (liveDerives w).trans_produces (finish w hw)

private def future (q : Fin 4) (w : List Bool) : Prop :=
  [true,false,true] <:+: w ∨ (q = 1 ∧ [false,true] <+: w) ∨
    (q = 2 ∧ [true] <+: w) ∨ q = 3

private theorem future_correct (q : Fin 4) (w : List Bool) :
    detector.evalFrom q w = 3 ↔ future q w := by
  induction w generalizing q with
  | nil => simp [future]
  | cons b w ih =>
    rw [DFA.evalFrom_cons, ih]
    fin_cases q <;> cases b <;>
      simp [detector, future, List.infix_cons_iff, List.cons_prefix_cons] <;> tauto

/-- **The traced grammar generates exactly the words containing 101.**
Over the bit alphabet, a word belongs to the right-linear grammar's language precisely when
it contains $101$ as a contiguous substring. Equivalently the four-state detector accepts it.
The empty word and every word that only ends in the incomplete prefix $10$ without an earlier
match are excluded.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.2.2, pp. 28–29 and §3.3.1, pp. 102–103. These sections give the particular
detector and its equivalent grammar, not just the general existence of some grammar. -/
theorem language_exact : grammar.language = detector.accepts ∧
    detector.accepts = {w | [true,false,true] <:+: w} := by
  constructor
  · ext w
    rw [ContextFreeGrammar.mem_language_iff, reachable_iff]
    change _ ↔ detector.eval w = 3
    constructor
    · rintro (⟨v,he⟩ | ⟨v,hv,he⟩)
      · have hmem : N (detector.eval v) ∈ w.map (T : Bool → Symbol Bool (Fin 4)) := by simp [he]
        simp at hmem
      · have hi : w = v := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) he
        exact hi ▸ hv
    · exact fun h => Or.inr ⟨w,h,rfl⟩
  · ext w
    change detector.evalFrom 0 w = 3 ↔ [true,false,true] <:+: w
    simpa [future] using future_correct 0 w

end SubstringTrace
