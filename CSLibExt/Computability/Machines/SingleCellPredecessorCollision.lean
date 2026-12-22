/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.TuringMachine.ReversibleTuringMachineGroup
import Mathlib.Tactic

/-! # Exact predecessor tests for one-cell write-and-move tables -/

@[expose] public section
namespace HeadPreimages
open Cslib.ReversibleTuringMachine

/-- **Execute a single read/write transition on a two-sided tape.**
The table takes state and scanned symbol to next state, written symbol and integer head
displacement. One ordinary left or right move is the special case of displacement $-1$
or $1$. The tape is the absolute contents function from the native moving-head model.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, transition table semantics, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This specializes
the read/write/move semantics to one overwritten cell. -/
def applyRow {A Q : Type*} (F : Q × A → Q × A × Int) (c : Configuration A Q Int) :
    Configuration A Q Int :=
  let r := F (c.state,c.tape c.head)
  ⟨Function.update c.tape c.head r.2.1,r.1,c.head+r.2.2⟩

/-- **Reconstruct a candidate predecessor from a successor and an incoming table key.**
Undo the displacement, restore the scanned symbol at the old address, and restore the
old state. The candidate works exactly when the new state and written symbol match the
successor's state and contents at that recovered address.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, transition table semantics, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a reverse
check of the source model's one-cell transition. -/
def undo {A Q : Type*} (F : Q × A → Q × A × Int) (c : Configuration A Q Int) (k : Q × A) :
    Configuration A Q Int :=
  let h := c.head-(F k).2.2; ⟨Function.update c.tape h k.2,k.1,h⟩

/-- **Table keys decide global injectivity without enumerating tape configurations.**
Any two entries with the same next state must agree about the incoming displacement;
within that group the written symbol must identify the key. Together these conditions
are equivalent to injectivity on complete configurations. Only the two-sided tape and
the single read/write address are assumed; this is not a theorem about injectivity after
running until halt or about multi-cell local rules.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, transition table semantics, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
forward deterministic transitions. The collision criterion and predecessor reconstruction are
derived here, not asserted by the source. -/
theorem table {A Q : Type*} (F : Q × A → Q × A × Int) :
    (∀ c k, applyRow F (undo F c k)=c ↔ (F k).1=c.state ∧ c.tape (c.head-(F k).2.2)=(F k).2.1) ∧
    (Function.Injective (applyRow F) ↔ ∀ k l, (F k).1=(F l).1 →
      (F k).2.2=(F l).2.2 ∧ ((F k).2.1=(F l).2.1 → k=l)) := by
  classical
  have key (c : Configuration A Q Int) (k : Q × A) :
      ((undo F c k).state,(undo F c k).tape (undo F c k).head)=k := by simp [undo]
  have spec (c : Configuration A Q Int) (k : Q × A) : applyRow F (undo F c k)=c ↔
      (F k).1=c.state ∧ c.tape (c.head-(F k).2.2)=(F k).2.1 := by
    simp only [applyRow,undo,Function.update_self,Prod.mk.eta,Function.update_idem,sub_add_cancel]
    constructor
    · intro h; refine ⟨congrArg Configuration.state h,?_⟩
      have t := congrFun (congrArg Configuration.tape h) (c.head-(F k).2.2); simpa using t.symm
    · rintro ⟨s,t⟩; apply Configuration.ext <;> simp [←t,s]
  have original (c : Configuration A Q Int) : undo F (applyRow F c) (c.state,c.tape c.head)=c := by
    apply Configuration.ext <;> simp [applyRow,undo]
  refine ⟨spec,?_⟩; constructor
  · intro inj k l same
    have obstruction (h : (F k).2.2≠(F l).2.2 ∨ (F k).2.1=(F l).2.1) : k=l := by
      let pos := fun z => 0-(F z).2.2
      let t : Int → A := Function.update (fun _ => (F k).2.1) (pos l) (F l).2.1
      let c : Configuration A Q Int := ⟨t,(F k).1,0⟩
      have hk : applyRow F (undo F c k)=c := (spec ..).2 ⟨rfl,by
        change t (pos k)=_; by_cases eq : pos k=pos l
        · have mv : (F k).2.2=(F l).2.2 := by simp_all [pos]
          simp [t,eq,h.resolve_left (not_not.mpr mv)]
        · simp [t,eq]⟩
      have hl : applyRow F (undo F c l)=c := (spec ..).2 ⟨same.symm,by simp [c,t,pos]⟩
      have both := inj (hk.trans hl.symm)
      have eq := congrArg (fun v : Configuration A Q Int => (v.state,v.tape v.head)) both
      simpa only [key] using eq
    exact ⟨by by_contra h; exact h (congrArg (fun z => (F z).2.2) (obstruction (Or.inl h))),
      fun h => obstruction (Or.inr h)⟩
  · intro rule c d eq; let k := (c.state,c.tape c.head); let l := (d.state,d.tape d.head)
    have hk := (spec (applyRow F c) k).1 (by rw [original])
    have hl := (spec (applyRow F d) l).1 (by rw [original]); rw [←eq] at hl
    obtain ⟨mv,uniq⟩ := rule k l (hk.1.trans hl.1.symm)
    have kl := uniq (by rw [←hk.2,←hl.2,mv])
    calc c = undo F (applyRow F c) k := (original c).symm
         _ = undo F (applyRow F d) l := by rw [eq,kl]
         _ = d := original d

end HeadPreimages
