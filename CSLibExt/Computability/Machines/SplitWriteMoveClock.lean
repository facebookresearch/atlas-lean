/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! # A write-only tick followed by a move-only tick -/

@[expose] public section
namespace SplitMotion

/-- **Apply an ordinary combined write and motion to the scanned cell.**
A missing instruction freezes the configuration. A present instruction names the next
state, replacement symbol and direction (true for right). A left move at zero clamps to zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
combined-action model compared with the separated-action variant. -/
def step {Q A : Type*} (δ : Q → A → Option (Q × A × Bool))
    (c : Q × Nat × (Nat → A)) : Q × Nat × (Nat → A) :=
  match δ c.1 (c.2.2 c.2.1) with
  | none => c
  | some (q,a,b) => (q,if b then c.2.1+1 else c.2.1-1,Function.update c.2.2 c.2.1 a)

/-- **Separate the table lookup and write from the following remembered motion.**
A left-injected control is ready to look up an instruction. A missing instruction leaves the
ready configuration unchanged. Otherwise the first tick writes at the current head and stores the
target state and direction. The pending (right-injected) tick enters that state without a lookup
or write, moving right for `true` and left for `false`, with left clamped at zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This implements the
write-or-move convention described in the text. -/
def tick {Q A : Type*} (δ : Q → A → Option (Q × A × Bool))
    (c : (Q ⊕ (Q × Bool)) × Nat × (Nat → A)) : (Q ⊕ (Q × Bool)) × Nat × (Nat → A) :=
  match c.1 with
  | .inl p => match δ p (c.2.2 c.2.1) with
    | none => c
    | some (q,a,b) => (.inr (q,b),c.2.1,Function.update c.2.2 c.2.1 a)
  | .inr (q,b) => (.inl q,if b then c.2.1+1 else c.2.1-1,c.2.2)

/-- **A missing instruction is a halt only in a ready simulated control.**
Pending moves are not halts even when the state remembered for the next lookup has no
outgoing instruction. This distinction fixes the first halting time exactly.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This specifies
halting in the two-phase compilation used here. -/
def halted {Q A : Type*} (δ : Q → A → Option (Q × A × Bool))
    (c : (Q ⊕ (Q × Bool)) × Nat × (Nat → A)) : Bool :=
  match c.1 with | .inl q => (δ q (c.2.2 c.2.1)).isNone | .inr _ => false

/-- **Even ticks reproduce complete steps and the first missing lookup occurs at twice its time.**
For an arbitrary input configuration, after twice the source step count the control is
ready and its tape and head agree exactly. If the first missing instruction in the source
is at time $n$, the simulator first halts at time $2n$, not on the preceding pending move.
No source table lookup is needed in the move-only half of a simulated transition.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes the machine conventions. The clock and first-halt correspondence for this explicit
compilation are proved here. -/
theorem clock {Q A : Type*} (δ : Q → A → Option (Q × A × Bool))
    (c : Q × Nat × (Nat → A)) (n : Nat) :
    let lift := fun z : Q × Nat × (Nat → A) => (Sum.inl (β:=Q × Bool) z.1,z.2)
    let run := fun k => (step δ)^[k] c; let sim := fun k => (tick δ)^[k] (lift c)
    sim (2*n)=lift (run n) ∧
    (halted δ (lift (run n))=true → (∀ k<n, halted δ (lift (run k))=false) →
      halted δ (sim (2*n))=true ∧ ∀ j<2*n, halted δ (sim j)=false) := by
  intro lift run sim
  have two (z : Q × Nat × (Nat → A)) : tick δ (tick δ (lift z))=lift (step δ z) := by
    rcases z with ⟨q,i,t⟩; cases e : δ q (t i) with
    | none => simp [tick,step,lift,e]
    | some p => obtain ⟨r,a,b⟩ := p; simp [tick,step,lift,e]
  have evenTick (k : Nat) : sim (2*k)=lift (run k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (tick δ)^[_] _ = lift ((step δ)^[_] c)
      rw [Nat.mul_succ,Function.iterate_succ_apply',Function.iterate_succ_apply',
        Function.iterate_succ_apply']; exact (congrArg (tick δ ∘ tick δ) ih).trans (two _)
  refine ⟨evenTick _,?_⟩; intro h earlier; refine ⟨by simpa [evenTick] using h,?_⟩
  intro j lt; let k := j/2; have sk : k<n := by dsimp [k]; omega
  by_cases e : j%2=0
  · rw [show j=2*k by dsimp [k]; omega,evenTick]; exact earlier _ sk
  · rw [show j=2*k+1 by dsimp [k]; omega]; change halted δ ((tick δ)^[_] _)=false
    rw [Function.iterate_succ_apply']; change halted δ (tick δ (sim (2*k)))=false
    rw [evenTick]; have z := earlier k sk; generalize run k=u at z ⊢
    rcases u with ⟨r,i,t⟩; cases g : δ r (t i) with
    | none => simp [halted,lift,g] at z
    | some p => rcases p with ⟨q,a,b⟩; simp [tick,halted,lift,g]

end SplitMotion
