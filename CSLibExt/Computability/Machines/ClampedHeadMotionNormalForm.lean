/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Clamped half-tape motion as unmatched retreats and advances -/

@[expose] public section
namespace ClampedMotion

/-- **Perform a finite trace of head moves from an arbitrary nonnegative cell index.**
True advances one cell and false retreats one cell, except that a retreat at zero stays
at zero. Moves are already fixed and do not read or write tape symbols.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This uses the
semi-infinite tape with an explicitly clamped endpoint. -/
def run (s : List Bool) (i : Nat) := s.foldl (fun x b => if b then x+1 else x-1) i

/-- **Count unmatched left moves and the uncancelled suffix of right moves.**
When prepending a right move one outstanding retreat can cancel it, independently of
the initial position. A prepended left move instead adds a retreat to the front.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This constructs a
normal form for the chosen boundary convention. -/
def normal : List Bool → Nat × Nat
  | [] => (0,0)
  | false::s => let (p,q) := normal s; (p+1,q)
  | true::s => let (p,q) := normal s; if p=0 then (0,q+1) else (p-1,q)

/-- **The unique shortest normal form is a block of retreats followed by a block of advances.**
For all initial indices the trace acts by subtracting the first parameter with truncation
and then adding the second. Two traces induce the same action precisely when their
parameters agree. The displayed representative has shortest length amongst equivalent
traces; each erased cancellation reduces the length by two. Uniqueness refers to the
normal parameters, not to a machine's control path on a fixed input.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the tape model. The invariant, cancellation length and minimal representative are proved here
for fixed motion traces. -/
theorem canonical (s : List Bool) :
    let p := (normal s).1; let q := (normal s).2
    (∀ i, run s i=i-p+q) ∧ (∃ k, s.length=p+q+2*k) ∧
    normal (List.replicate p false++List.replicate q true)=(p,q) ∧
    ∀ t, ((∀ i, run s i=run t i) ↔ normal s=normal t) ∧
      ((∀ i, run s i=run t i) → p+q ≤ t.length) := by
  have act (w : List Bool) : (∀ i, run w i=i-(normal w).1+(normal w).2) ∧
      ∃ k, w.length=(normal w).1+(normal w).2+2*k := by
    induction w with
    | nil => simp [run,normal]
    | cons b w ih =>
      obtain ⟨a,k,h⟩ := ih; cases e : normal w with | mk u v =>
        simp only [e] at a h; cases b with
        | false =>
          refine ⟨fun i => ?_,k,?_⟩
          · change run w (i-1)=_; rw [a]; simp [normal,e]; omega
          · simp [normal,e]; omega
        | true =>
          by_cases z : u=0
          · refine ⟨fun i => ?_,k,?_⟩
            · change run w (i+1)=_; rw [a]; simp [normal,e,z]; omega
            · simp [normal,e,z]; omega
          · refine ⟨fun i => ?_,k+1,?_⟩
            · change run w (i+1)=_; rw [a]; simp [normal,e,z]; omega
            · simp [normal,e,z]; omega
  have repr (p q : Nat) : normal (List.replicate p false++List.replicate q true)=(p,q) := by
    induction p with
    | zero => induction q with
              | zero => rfl
              | succ q ih => simp only [List.replicate_zero,List.nil_append] at ih ⊢
                             simp [List.replicate_succ,normal,ih]
    | succ p ih => simp [List.replicate_succ,List.cons_append,normal,ih]
  refine ⟨(act s).1,(act s).2,repr ..,?_⟩; intro t
  have equiv : (∀ i, run s i=run t i) ↔ normal s=normal t := by
    constructor
    · intro h; have h0 := h 0; have hb := h ((normal s).1+(normal t).1)
      simp only [(act s).1,(act t).1] at h0 hb; apply Prod.ext <;> omega
    · intro h i; simp [(act s).1,(act t).1,h]
  refine ⟨equiv,fun h => ?_⟩; obtain ⟨k,e⟩ := (act t).2; rw [equiv.mp h]; omega

end ClampedMotion
