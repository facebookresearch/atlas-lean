/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListCount
public import MathlibExt.Computability.TuringMachine.StackEmbedding

/-!
# Boolean fields and framed-list counts in composable stack programs

Read the exact singleton Boolean encoding, and count delimiter frames by
reusing the existing physical unary list counter. These operations need no
iteration in the value of a binary numeral.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Consume a Boolean payload.** Only a singleton word is accepted.

Source: derived here. -/
def readBool (a : K) : Program K Bool := StackProgram.Code.atom fun ret =>
  let finish (b : Bool) := .peek a (fun _ o => o.isSome) <| .branch id
    (.goto fun _ => ret none) (.goto fun _ => ret (some b))
  .peek a (fun _ o => o.isSome) <| .branch id
    (.pop a (fun _ o => o.getD false) <| .branch id (finish true) (finish false))
    (.goto fun _ => ret none)

/-- **Boolean field decoding in one TM2 step.** The field stack is empty on success.

Source: derived here. -/
theorem readBool_run (a : K) (S : Store K) :
    Works (readBool a) 1 S ((bitDecode (α := Bool) (S a)).map fun b => (b, update S a [])) := by
  intro L M pc ret h v
  have hm := h ()
  cases hw : S a with
  | nil =>
    refine ⟨none, S, false, (Run.single ?_).le le_rfl, ?_⟩
    · simp [hm, readBool, StackProgram.Code.atom, TM2.stepAux, hw]
    · rfl
  | cons b tail =>
    cases tail with
    | nil =>
      refine ⟨some b, update S a [], false, (Run.single ?_).le le_rfl, ?_⟩
      · cases b <;> simp [hm, readBool, StackProgram.Code.atom, TM2.stepAux, hw]
      · rfl
    | cons c tail =>
      refine ⟨none, update S a (c :: tail), true, (Run.single ?_).le le_rfl, ?_⟩
      · cases b <;> simp [hm, readBool, StackProgram.Code.atom, TM2.stepAux, hw]
      · rfl

/-- **Place the list counter in three distinct caller stacks.**

Source: derived here. -/
def countEmbedding (a tmp count : K) (hat : a ≠ tmp) (hac : a ≠ count) (htc : tmp ≠ count) :
    SEmb (fun _ : ListCount.K => Bool) (fun _ : K => Bool) where
  e
    | .input => a
    | .scratch => tmp
    | .count => count
  inj := by
    intro j k h
    cases j <;> cases k <;> simp_all
  ι _ := Equiv.refl Bool

/-- **Count the frames of a natural-number list.** The count is returned as a physical unary
word and can be used directly as a bound on loops or indexing.

Source: derived here by embedding the existing `ListCount` machine. -/
def countNatList (a tmp count : K) (hat : a ≠ tmp) (hac : a ≠ count) (htc : tmp ≠ count) :
    Program K Unit where
  Lab := ListCount.Lab
  start := .loop
  prog pc ret l := mapS (countEmbedding a tmp count hat hac htc)
    (fun x => match x with | .good => ret (some ()) | .bad => ret none | _ => pc x)
    (ListCount.prog l)

/-- **The list count has a linear TM2 bound and rejects malformed frames.**

Source: derived here. -/
theorem countNatList_run (a t c : K) (hat : a ≠ t) (hac : a ≠ c) (htc : t ≠ c)
    (S : Store K) (ht : S t = []) (hc : S c = []) :
    Works (countNatList a t c hat hac htc) (4 * (S a).length + 2) S
      ((bitDecode (α := List ℕ) (S a)).map fun as =>
        ((), setTwo S a c [] (List.replicate as.length true))) := by
  intro L M pc ret hp v
  let E := countEmbedding a t c hat hac htc
  let dst (l : ListCount.Lab) := match l with
    | .good => ret (some ())
    | .bad => ret none
    | _ => pc l
  have hm : Embeds E dst ListCount.prog M := by
    intro l
    cases l with
    | loop => exact Or.inl (hp .loop)
    | block => exact Or.inl (hp .block)
    | bump => exact Or.inl (hp .bump)
    | clear => exact Or.inl (hp .clear)
    | good => exact Or.inr rfl
    | bad => exact Or.inr rfl
  have hagree : Agree E (ListCount.st (S a) [] []) S := by
    intro k
    cases k <;> simp [E, countEmbedding, ListCount.st, ht, hc]
  obtain ⟨w, U, hrun, hout, hU⟩ := ListCount.run_embedded E dst hm (S a) v S hagree
  cases hd : bitDecode (α := List ℕ) (S a) with
  | none =>
    have he : (if (bitDecode (α := List ℕ) (S a)).isSome
        then ListCount.Lab.good else ListCount.Lab.bad) = .bad := by rw [hd]; rfl
    rw [he] at hrun
    exact ⟨none, U, w, hrun, rfl⟩
  | some as =>
    have he : (if (bitDecode (α := List ℕ) (S a)).isSome
        then ListCount.Lab.good else ListCount.Lab.bad) = .good := by rw [hd]; rfl
    rw [he] at hrun
    have hdata := hU as hd
    have hstate : U = setTwo S a c [] (List.replicate as.length true) := by
      funext k
      by_cases ka : k = a
      · subst k
        simpa [E, countEmbedding, ListCount.st, setTwo, hac] using
          (hdata ListCount.K.input).symm
      by_cases kc : k = c
      · subst k
        simpa [E, countEmbedding, ListCount.st, setTwo] using hdata ListCount.K.count
      by_cases kt : k = t
      · subst k
        simpa [E, countEmbedding, ListCount.st, setTwo, ka, kc, ht] using
          (hdata ListCount.K.scratch).symm
      have hn : ∀ j, E.e j ≠ k := by
        intro j
        cases j with
        | input => exact Ne.symm ka
        | scratch => exact Ne.symm kt
        | count => exact Ne.symm kc
      simpa [setTwo, ka, kc] using hout k hn
    rw [hstate] at hrun
    exact ⟨some (), _, w, hrun, rfl⟩

end Cslib.Complexity.PolynomialEncoding.StackWords
