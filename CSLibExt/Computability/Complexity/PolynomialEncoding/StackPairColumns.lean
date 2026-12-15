/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair

/-!
# Read the two endpoint columns of a raw list of edges

Reuse the checked list-of-natural-pairs parser and normalizer without changing
its instructions. On success, it supplies canonical framed columns, rejects
malformed outer or pair frames, and restores its work stacks. A caller can
read either column with the same physical index without modifying the table.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Place the pair-list parser in a caller's stacks.**

Source: derived here. -/
def pairListEmbedding (k : ListNatPair.K ↪ K) :
    SEmb (fun _ : ListNatPair.K => Bool) (fun _ : K => Bool) where
  e := k
  inj := k.injective
  ι _ := Equiv.refl Bool

/-- **Project the two columns.** This is an embedding of the existing TM2 component.

Source: derived here. -/
def projectNatPairs (k : ListNatPair.K ↪ K) : Program K Unit where
  Lab := ListNatPair.Lab
  start := .loop
  prog pc ret l := mapS (pairListEmbedding k)
    (fun x => match x with | .good => ret (some ()) | .bad => ret none | _ => pc x)
    (ListNatPair.prog l)

/-- **The terminal store for the projected columns.** Normalized outputs use the ordinary
`List ℕ` codec; the raw pair-list input and all the other used stacks are empty.

Source: derived here. -/
def pairListResult (as : List (ℕ × ℕ)) : ListNatPair.K → List Bool :=
  ListNatPair.st [] [] [] (bitEncode (as.map Prod.fst))
    (bitEncode (as.map Prod.snd)) (NatPair.st [] [] [] [] [] [])

/-- **The columns are the exact decoded endpoints.** The routine covers noncanonical natural
payloads and all malformed frames, with an actual linear run bound. Scratch state after failure
is not assumed to be usable.

Source: derived here. -/
theorem projectNatPairs_run (k : ListNatPair.K ↪ K) (S : Store K)
    (hempty : ∀ i, i ≠ ListNatPair.K.input → S (k i) = []) :
    (projectNatPairs k).Runs (16 * (S (k .input)).length + 3) S fun ans T =>
      let outcome := bitDecode (α := List (ℕ × ℕ)) (S (k .input))
      ans = outcome.map (fun _ => ()) ∧ Frame (pairListEmbedding k) S T ∧
        ∀ as, outcome = some as → Agree (pairListEmbedding k) (pairListResult as) T := by
  intro L M pc ret hp v
  let E := pairListEmbedding k
  let dst (l : ListNatPair.Lab) := match l with
    | .good => ret (some ())
    | .bad => ret none
    | _ => pc l
  have hm : Embeds E dst ListNatPair.prog M := by
    intro l
    cases l with
    | good => exact Or.inr rfl
    | bad => exact Or.inr rfl
    | loop => exact Or.inl (hp .loop)
    | block => exact Or.inl (hp .block)
    | back => exact Or.inl (hp .back)
    | pair l => exact Or.inl (hp (.pair l))
    | emit b => exact Or.inl (hp (.emit b))
    | finish b => exact Or.inl (hp (.finish b))
  let x := S (k .input)
  have hagree : Agree E (ListNatPair.st x [] [] [] [] (NatPair.st [] [] [] [] [] [])) S := by
    intro j
    have h (i : ListNatPair.K) (hi : i ≠ .input) : S (E.e i) = [] := hempty i hi
    cases j with
    | input =>
      change x = x.map id
      rw [List.map_id]
    | acc b => cases b <;> exact h _ (by decide)
    | output b => cases b <;> exact h _ (by decide)
    | pair j =>
      cases j with
      | pair q => cases q <;> exact h _ (by decide)
      | buffer | left | right => exact h _ (by decide)
  obtain ⟨w, T, hrun, hframe, hout⟩ := ListNatPair.run_embedded E dst hm x v S hagree
  cases hd : bitDecode (α := List (ℕ × ℕ)) x with
  | none =>
    have hl : (if (bitDecode (α := List (ℕ × ℕ)) x).isSome then .good else .bad) =
        ListNatPair.Lab.bad := by rw [hd]; rfl
    rw [hl] at hrun
    refine ⟨none, T, w, hrun, rfl, hframe, ?_⟩
    intro as ha
    cases ha
  | some as =>
    have hl : (if (bitDecode (α := List (ℕ × ℕ)) x).isSome then .good else .bad) =
        ListNatPair.Lab.good := by rw [hd]; rfl
    rw [hl] at hrun
    refine ⟨some (), T, w, hrun, rfl, hframe, ?_⟩
    intro bs hb
    obtain rfl := Option.some.inj hb
    exact hout as hd

end Cslib.Complexity.PolynomialEncoding.StackWords
