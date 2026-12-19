/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Self-delimiting binary grammar tokens -/

@[expose] public section
namespace GrammarTokens

/-- **Binary spelling of a grammar token.**
A token has a class numbered 0, 1 or 2 and a zero-based ordinal $n$. Its spelling consists
of the class number of zeros, then $n+1$ ones, then a zero delimiter. The notes use the
first four ordinals of class zero for punctuation; unused ordinals are lexical codes only.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.6, p. 11, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
is the three-class code from the example, with zero-based ordinals. -/
def code (p : Fin 3 × Nat) : List Bool :=
  List.replicate p.1.val false ++ List.replicate (p.2+1) true ++ [false]

private def tailOnes : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::w => some (0,w)
  | true::w => (tailOnes w).map fun (k,u) => (k+1,u)

private theorem run_spec (w : List Bool) (k : Nat) (u : List Bool) :
    tailOnes w = some (k,u) ↔ w = List.replicate k true ++ false::u := by
  induction w generalizing k with
  | nil => cases k <;> simp [tailOnes,List.replicate_succ]
  | cons b w ih => cases b <;> cases k <;>
      simp [tailOnes,List.replicate_succ,Option.map_eq_some_iff,Prod.exists,ih]

/-- **Read one token and return its untouched suffix.**
No more than two leading zeros are permitted. At least one following one and its terminating
zero must be present. Input after that delimiter is returned without being parsed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.6, p. 11, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
decoder is supplied here to verify the asserted unambiguous token recovery. -/
@[no_expose] def readOne : List Bool → Option ((Fin 3 × Nat) × List Bool)
  | true :: w => (tailOnes w).map fun (n,u) => ((0,n),u)
  | false :: true :: w => (tailOnes w).map fun (n,u) => ((1,n),u)
  | false :: false :: true :: w => (tailOnes w).map fun (n,u) => ((2,n),u)
  | _ => none

private theorem parse_code (p : Fin 3 × Nat) (u : List Bool) :
    readOne (code p ++ u) = some (p,u) := by
  obtain ⟨tag,n⟩ := p
  have h := (run_spec (List.replicate n true ++ false::u) n u).2 rfl
  fin_cases tag <;> simp [code,List.replicate_succ,List.append_assoc,readOne,h]

private theorem parse_sound (w : List Bool) {p : Fin 3 × Nat} {u : List Bool}
    (h : readOne w = some (p, u)) : w = code p ++ u := by
  cases w with
  | nil => contradiction
  | cons b w =>
    cases b with
    | true =>
      obtain ⟨⟨n,z⟩,hz,he⟩ := Option.map_eq_some_iff.mp (show (tailOnes w).map _ = _ from h)
      cases he; rw [(run_spec _ _ _).1 hz]; simp [code,List.replicate_succ,List.append_assoc]
    | false =>
      cases w with
      | nil => contradiction
      | cons b w => cases b with
        | true =>
          obtain ⟨⟨n,z⟩,hz,he⟩ := Option.map_eq_some_iff.mp (show (tailOnes w).map _ = _ from h)
          cases he; rw [(run_spec _ _ _).1 hz]; simp [code,List.replicate_succ,List.append_assoc]
        | false =>
          cases w with
          | nil => contradiction
          | cons b w => cases b with
            | false => contradiction
            | true =>
              obtain ⟨⟨n,z⟩,hz,he⟩ := Option.map_eq_some_iff.mp h
              cases he; rw [(run_spec _ _ _).1 hz]
              simp [code,List.replicate_succ,List.append_assoc]

/-- **Exact streaming decode with a token budget.**
Return the whole token list, or fail on a bad spelling or insufficient budget. An empty
stream succeeds even at zero budget. Parsing consumes the suffix left by the preceding token.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.6, p. 11, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
budgeted parser and its failure behavior are defined here. -/
def parse : Nat → List Bool → Option (List (Fin 3 × Nat))
  | _, [] => some []
  | 0, _::_ => none
  | k+1, b::w => do
    let (p,u) ← readOne (b::w)
    return p :: (← parse k u)

/-- **A successful parse characterizes the encoded stream.**
For every budget $k$, binary stream $w$ and token list $v$, decoding gives $v$ exactly
when $w$ is the concatenation of its spellings and $v$ contains at most $k$ tokens. Thus
two lists with the same encoded stream are identical, regardless of token boundaries.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.6, p. 11, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
result establishes injectivity at the lexical level, not grammar validity. -/
theorem parse_iff (k : Nat) (w : List Bool) (v : List (Fin 3 × Nat)) :
    parse k w = some v ↔ w = v.flatMap code ∧ v.length ≤ k := by
  have nonempty (p : Fin 3 × Nat) : code p ≠ [] := by simp [code]
  induction k generalizing w v with
  | zero => cases w <;> cases v <;> simp [parse,nonempty]
  | succ k ih =>
    cases w with
    | nil => cases v <;> simp [parse,nonempty]
    | cons b w =>
      constructor
      · intro h; cases he : readOne (b::w) with
        | none => simp [parse,he] at h
        | some a =>
          obtain ⟨p,u⟩ := a; cases ht : parse k u with
          | none => simp [parse,he,ht] at h
          | some vs =>
            have eq : p::vs = v := by simpa [parse,he,ht] using h
            subst v; obtain ⟨e,hk⟩ := (ih _ _).1 ht
            exact ⟨(parse_sound _ he).trans (by simp [e]),by simp [hk]⟩
      · rintro ⟨e,hk⟩; cases v with
        | nil => simp at e
        | cons p vs =>
          have hp := parse_code p (vs.flatMap code)
          change b::w = code p ++ vs.flatMap code at e
          rw [←e] at hp
          have ht := (ih (vs.flatMap code) vs).2 ⟨rfl,by simpa using hk⟩
          simp [parse,hp,ht]

end GrammarTokens
