/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A local audit of an adaptive existential-oracle transcript -/

@[expose] public section
namespace OracleAudit

/-- **An adaptive query tree chooses its continuation from the received answer.**
A leaf records the final Boolean verdict. Queries need not be distinct and need not all
have the same depth. Other nondeterministic choices made before replay are regarded as fixed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This captures oracle questions
depending on earlier proposed answers. -/
inductive Tree (Q : Type*) where | leaf (v : Bool) | ask (q : Q) (no yes : Tree Q)

/-- **Follow the actual oracle answers to a leaf.**
The oracle itself is represented as a Boolean function. The audit theorem requires it to
be true exactly for queries admitting at least one witness to the supplied relation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the reference computation
against which the guessed transcript is verified. -/
def eval {Q : Type*} (oracle : Q → Bool) : Tree Q → Bool
  | .leaf b => b | .ask q l r => if oracle q then eval oracle r else eval oracle l

/-- **Replay a proposed tape of optional witnesses, returning the list of negative queries.**
A present witness must certify the current query, and follows the positive branch. An
absent witness proposes a negative answer, records that query and follows the other branch.
Reject on a false leaf, an invalid positive certificate, or an arity mismatch at either end.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gathers the universally checked
obligations from one adaptive accepting path. -/
def replay {Q W : Type*} (verify : Q → W → Bool) : Tree Q → List (Option W) → Option (List Q)
  | .leaf b,[] => if b then some [] else none
  | .leaf _,_::_ | .ask ..,[] => none
  | .ask q l _,none::ws => (replay verify l ws).map (q::·)
  | .ask q _ r,some w::ws => if verify q w then replay verify r ws else none

/-- **One universal query-position challenge suffices to validate every negative answer.**
The true computation accepts just when some proposed tape replays to an accepting leaf
with valid positive witnesses and no negative query admits a witness. A universal
challenger need name only one recorded query and one candidate witness. This characterizes
finite accepting transcripts; it does not supply polynomial bounds on their encodings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses existential guesses
followed by universal checks of negative answers. The finite tree and arity-sensitive tape
checker are implemented here. -/
theorem audit {Q W : Type*} (verify : Q → W → Bool) (oracle : Q → Bool)
    (exactO : ∀ q, oracle q = true ↔ ∃ w, verify q w = true) (t : Tree Q) :
    eval oracle t=true ↔ ∃ ws bad, replay verify t ws=some bad ∧
      ∀ q ∈ bad, ∀ w, verify q w=false := by
  induction t with
  | leaf b =>
    constructor
    · intro h; change b=true at h; subst b; exact ⟨[],[],rfl,by simp⟩
    · rintro ⟨ws,bad,h,_⟩; cases ws <;> cases b <;> simp_all [eval,replay]
  | ask q l r il ir =>
    constructor
    · intro h; cases e : oracle q with
      | false =>
        obtain ⟨ws,b,z,ok⟩ := il.1 (by simpa [eval,e] using h)
        refine ⟨none::ws,q::b,by simp [replay,z],?_⟩; intro p m w
        rcases List.mem_cons.mp m with rfl|m
        · cases g : verify p w with
          | false => rfl
          | true => have := (exactO p).2 ⟨w,g⟩; simp_all
        · exact ok _ m _
      | true =>
        obtain ⟨w,g⟩ := (exactO q).1 e; obtain ⟨ws,b,z,ok⟩ := ir.1 (by simpa [eval,e] using h)
        exact ⟨some w::ws,b,by simp [replay,g,z],ok⟩
    · rintro ⟨ws,b,z,ok⟩; cases ws with
      | nil => simp [replay] at z
      | cons a ws => cases a with
        | none =>
          cases g : replay verify l ws with
          | none => simp [replay,g] at z
          | some bs =>
            simp only [replay,g,Option.map_some,Option.some.injEq] at z; subst b
            have eq : oracle q=false := by
              cases h : oracle q with
              | false => rfl
              | true => obtain ⟨w,hw⟩ := (exactO q).1 h; have := ok q (by simp) w; simp_all
            simpa [eval,eq] using il.2 ⟨ws,bs,g,fun p m w => ok p (by simp [m]) w⟩
        | some w =>
          cases h : verify q w with
          | false => simp [replay,h] at z
          | true => have e := (exactO q).2 ⟨w,h⟩
                    simpa [eval,e] using ir.2 ⟨ws,b,by simpa [replay,h] using z,ok⟩

end OracleAudit
