/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Direct addressing and nonperiodicity of successively longer unary runs -/

@[expose] public section
namespace RunAddress

/-- **Give the position of the delimiter that starts a numbered run.**
Run zero consists of a zero followed by one one. Each new run contains one more one than
the previous run, so the start advances by the old run length including its delimiter.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(b), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
increasing-block output sequence from the exercise. -/
def start : Nat → Nat
  | 0 => 0 | n+1 => start n+n+2

/-- **Advance the block index and within-block counter by a single output position.**
Position zero is a delimiter. Reset the offset after the final one and begin the next
block; otherwise advance the offset and keep the run number unchanged.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(b), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is an
address-level implementation of the requested infinite output. -/
def locate : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 => let (n,j) := locate i; if j=n+1 then (n+1,0) else (n,j+1)

/-- **Delimiters occur exactly at quadratic addresses and have no eventual positive period.**
The output bit at $i$ is one precisely when its computed offset is nonzero. Every offset
from zero through $n+1$ occurs exactly in block $n$, and the delimiter addresses obey
$2s_n=n(n+3)$. A proposed positive period eventually falls strictly inside a sufficiently
long run when shifted from a delimiter, so cannot preserve every later bit.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(b), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
prescribes the stream. The address inverse, closed form and nonperiodicity are derived here
with the first displayed zero at address zero. -/
theorem addresses (i n j : Nat) :
    2*start n=n*(n+3) ∧ (locate i=(n,j) ↔ i=start n+j ∧ j≤n+1) ∧
    ¬∃ p>0, ∃ t, ∀ m≥t, ((locate m).2=0 ↔ (locate (m+p)).2=0) := by
  have form (b : Nat) : 2*start b=b*(b+3) := by
    induction b with | zero => rfl | succ b ih => simp only [start]; nlinarith
  have forward (k : Nat) : k=start (locate k).1+(locate k).2 ∧ (locate k).2≤(locate k).1+1 := by
    induction k with
    | zero => exact ⟨rfl,by decide⟩
    | succ k ih => rcases e : locate k with ⟨b,d⟩; simp only [e] at ih
                   by_cases h : d=b+1 <;> simp [locate,e,h,start] <;> omega
  have inverse (b d : Nat) (le : d≤b+1) : locate (start b+d)=(b,d) := by
    induction b generalizing d with
    | zero => interval_cases d <;> rfl
    | succ b ih =>
      have first : locate (start (b+1))=(b+1,0) := by
        rw [show start (b+1)=(start b+(b+1))+1 by simp [start]; omega,locate,ih _ le_rfl]; simp
      induction d with
      | zero => simpa using first
      | succ d ind => rw [show start (b+1)+(d+1)=(start (b+1)+d)+1 by omega,locate,ind (by omega)]
                      simp; omega
  have lower (b : Nat) : b≤start b := by
    induction b with | zero => rfl | succ b ih => rw [start]; omega
  refine ⟨form _,⟨fun e => by simpa [e] using forward i,fun ⟨e,le⟩ => e ▸ inverse _ _ le⟩,?_⟩
  rintro ⟨p,hp,t,h⟩; let b := t+p
  have one := inverse b 0 (by omega); have another := inverse b p (by dsimp [b]; omega)
  have transfer := (h (start b) (by have := lower b; dsimp [b] at *; omega)).1
  rw [Nat.add_zero] at one; have bad := transfer (by rw [one])
  rw [another] at bad; exact (Nat.ne_of_gt hp) bad

end RunAddress
