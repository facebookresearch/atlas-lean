/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.ProofOutline
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for proof outlines and interference freedom -/

namespace Cslib.IMP.OwickiGries

private def nested : AnnCmd (Fin 8) Unit :=
  .seq (.ite {0} {6} (.basic {1} id) (.basic {2} (fun _ ↦ 3)))
    (.whileLoop {3} {7} {4} (.await {5} {5, 6} ()))

-- The first annotation is neither the guard nor an initial assertion of a branch.
example : nested.pre = {0} := rfl

-- Both branches, the loop's entry and invariant, and the await's annotation are included.
-- The three guards are not annotations.
example : nested.assertions =
    insert {0} ({ {1} } ∪ { {2} }) ∪ insert {3} (insert {4} { {5} }) := rfl

-- Surrounding tests add no actions or enabling conditions; only the await guard narrows an action.
example : nested.atomics =
    ({({1}, .inl id)} ∪ {({2}, .inl (fun _ ↦ 3))}) ∪ {({5} ∩ {5, 6}, .inr ())} := rfl

private def off : Set Bool := {false}
private def on : Set Bool := {true}
private def flipExec (_ : Unit) (s t : Bool) : Prop := t = !s
private def flipWhenOn : AnnCmd Bool Unit := .await Set.univ on ()

-- The guard is essential: a flip can start at false, but such an execution is disabled here.
private theorem flipWhenOn_correct : LocallyCorrect flipExec flipWhenOn off := by
  apply LocallyCorrect.await
  intro s t hs hstep
  have htrue : s = true := hs.2
  have hfalse : t = false := hstep.trans (by rw [htrue]; rfl)
  exact hfalse

-- Start by writing true, then run a loop that turns it off. Check all six local rules.
example : LocallyCorrect flipExec
    (.seq (.basic Set.univ (fun _ ↦ true))
      (.whileLoop on on Set.univ (.ite Set.univ on flipWhenOn (.basic off id)))) Set.univ := by
  apply LocallyCorrect.weaken (q := off)
  · apply LocallyCorrect.seq
    · exact LocallyCorrect.basic (fun _ _ ↦ rfl)
    · apply LocallyCorrect.whileLoop
      · exact Set.subset_univ _
      · exact Set.subset_univ _
      · apply LocallyCorrect.weaken (q := off)
        · apply LocallyCorrect.ite
          · exact Set.subset_univ _
          · intro s hs
            have h : s ≠ true := hs.2
            cases s
            · rfl
            · exact (h rfl).elim
          · exact flipWhenOn_correct
          · exact LocallyCorrect.basic (fun _ hs ↦ hs)
        · exact Set.subset_univ _
      · intro s hs
        have h : s ≠ true := hs.2
        cases s
        · rfl
        · exact (h rfl).elim
  · exact Set.subset_univ _

private def noExec {State : Type*} (_ : Unit) (_ _ : State) : Prop := False

-- An enabled body with no terminating runs satisfies a partial-correctness triple with false post.
example : LocallyCorrect noExec (.await (Set.univ : Set Bool) Set.univ ()) ∅ := by
  apply LocallyCorrect.await
  intro _ _ _ hstep
  exact hstep.elim

private def firstOff : Set (Bool × Bool) := {s | s.1 = false}
private def firstOn : Set (Bool × Bool) := {s | s.1 = true}
private def secondOff : Set (Bool × Bool) := {s | s.2 = false}
private def secondOn : Set (Bool × Bool) := {s | s.2 = true}
private def writeFirst : Bool × Bool → Bool × Bool := fun s ↦ (true, s.2)
private def writeSecond : Bool × Bool → Bool × Bool := fun s ↦ (s.1, true)

private def writes (i : Fin 2) : ProofOutline (Bool × Bool) Unit :=
  if i = 0 then (some (.basic firstOff writeFirst), firstOn)
  else (some (.basic secondOff writeSecond), secondOn)

-- Establish preservation from the write itself, without any interference-freedom result.
private theorem basic_respects {State : Type*} {c : AnnCmd State Unit} {r p : Set State}
    {f : State → State} (hactions : c.atomics = {(r, .inl f)})
    (hf : ∀ ⦃s⦄, s ∈ p → f s ∈ p) : c.Noninterfering noExec p := by
  apply AnnCmd.noninterfering_iff.mpr
  constructor
  · intro r' f' ha s _ hp
    rw [hactions, Set.mem_singleton_iff] at ha
    have hff : f' = f := Sum.inl.inj (congrArg Prod.snd ha)
    simpa only [hff] using hf hp
  · intro r' body ha
    rw [hactions, Set.mem_singleton_iff] at ha
    cases congrArg Prod.snd ha

example : InterferenceFree noExec writes := by
  constructor
  · intro i j hne actor hj
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · have hj' : some (.basic secondOff writeSecond) = some actor := hj
      obtain rfl := Option.some.inj hj'
      exact basic_respects (r := secondOff) (f := writeSecond) (p := firstOn) rfl (fun _ hs ↦ hs)
    · have hj' : some (.basic firstOff writeFirst) = some actor := hj
      obtain rfl := Option.some.inj hj'
      exact basic_respects (r := firstOff) (f := writeFirst) (p := secondOn) rfl (fun _ hs ↦ hs)
    · exact (hne rfl).elim
  · intro i j hne actor target hj hi p hp
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · have hj' : some (.basic secondOff writeSecond) = some actor := hj
      have hi' : some (.basic firstOff writeFirst) = some target := hi
      obtain rfl := Option.some.inj hj'
      obtain rfl := Option.some.inj hi'
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact basic_respects (r := secondOff) (f := writeSecond) (p := firstOff) rfl (fun _ hs ↦ hs)
    · have hj' : some (.basic firstOff writeFirst) = some actor := hj
      have hi' : some (.basic secondOff writeSecond) = some target := hi
      obtain rfl := Option.some.inj hj'
      obtain rfl := Option.some.inj hi'
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact basic_respects (r := firstOff) (f := writeFirst) (p := secondOff) rfl (fun _ hs ↦ hs)
    · exact (hne rfl).elim

private def flipWhenOff : AnnCmd Bool Unit := .await Set.univ off ()
private def stayOrFlip (_ : Unit) (s t : Bool) : Prop := t = s ∨ t = !s

-- An allowed outcome that preserves `off` does not excuse another that violates it.
private theorem flipWhenOff_interferes : ¬ flipWhenOff.Noninterfering stayOrFlip off := by
  intro h
  have hout : true ∈ off := (AnnCmd.noninterfering_iff.mp h).2 (Set.univ ∩ off) ()
    (Set.mem_singleton _) (s := false) (t := true) ⟨trivial, rfl⟩ rfl (Or.inr rfl)
  exact Bool.noConfusion hout

private def finishedPeer (i : Fin 2) : ProofOutline Bool Unit :=
  if i = 0 then (none, off) else (some flipWhenOff, Set.univ)

-- The step false → true violates even a terminated component's postcondition.
example : ¬ InterferenceFree stayOrFlip finishedPeer := by
  intro h
  exact flipWhenOff_interferes (h.post (i := 0) (j := 1) (by decide) rfl)

private def loop : AnnCmd Bool Unit := .whileLoop Set.univ ∅ off (.basic Set.univ id)
private def livePeer (i : Fin 2) : ProofOutline Bool Unit :=
  if i = 0 then (some loop, Set.univ) else (some flipWhenOff, Set.univ)

-- The same step violates a live loop invariant despite both postconditions being universal.
example : ¬ InterferenceFree stayOrFlip livePeer := by
  intro h
  have hinv : off ∈ loop.assertions := Or.inr (Or.inl rfl)
  exact flipWhenOff_interferes (h.assertion (i := 0) (j := 1) (by decide) rfl rfl hinv)

-- Terminated components have no actions, even when their postconditions disagree.
example (posts : Fin 2 → Set Bool) :
    InterferenceFree flipExec (fun i ↦ (none, posts i)) := by
  constructor
  · intro i j hne actor hj
    cases hj
  · intro i j hne actor target hj
    cases hj

example (outlines : Fin 0 → ProofOutline Bool Unit) : InterferenceFree flipExec outlines :=
  ⟨fun {i} _ _ ↦ i.elim0, fun {i} _ _ _ _ ↦ i.elim0⟩

-- A single component is not required to preserve its own postcondition.
example : InterferenceFree flipExec (fun _ : Fin 1 ↦ (some flipWhenOff, off)) :=
  ⟨fun hne _ ↦ (hne (Subsingleton.elim _ _)).elim,
    fun hne _ _ _ ↦ (hne (Subsingleton.elim _ _)).elim⟩

-- Client use: the successful family gives stability of the first post under the second write.
example (h : InterferenceFree noExec writes) :
    (AnnCmd.basic secondOff writeSecond).Noninterfering noExec firstOn :=
  h.post (i := 0) (j := 1) (by decide) rfl

end Cslib.IMP.OwickiGries
