/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Meetings of probes at different speeds on a configuration lasso -/

@[expose] public section
namespace OrbitMeeting

/-- **Identify the position of the $n$-th state of a prefix followed by a periodic cycle.**
Left positions are transient and are never revisited. Right positions are offsets from
the entry modulo the positive period. Distinct positions represent distinct configurations;
relabeling positions injectively therefore preserves equality tests by the probes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.1, configuration graph discussion before Claim 4.4, p. 77,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the finite-lasso model of
repetition in a deterministic configuration graph. -/
def atTime (mu period n : Nat) : Sum Nat Nat :=
  if n<mu then .inl n else .inr ((n-mu)%period)

/-- **Find the least positive multiple of the period not before the cycle entry.**
Round the larger of one and the prefix length up to the next multiple, allowing equality.
This excludes the trivial comparison at time zero when both probes start together.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.1, configuration graph discussion before Claim 4.4, p. 77,
<https://theory.cs.princeton.edu/complexity/book.pdf>, notes that a deterministic computation
that repeats a configuration loops forever. The passage does not contain this timing expression
for the double-speed probe. -/
def first (mu period : Nat) := ((max 1 mu + period-1)/period)*period

/-- **Relative speed controls meetings, whereas the meeting time itself controls reset.**
The slow probe takes one step per comparison and the fast one takes $r+1$, with $r>0$.
At a positive time $t$ they agree precisely past the entry when the period divides $rt$.
For double speed the indicated rounded multiple is the first positive meeting. If a
probe is restarted at zero and both then move at unit speed, they agree at time $k$
from restart exactly when $k$ has reached the entry and the period divides $t$. A meeting
at a higher speed alone need not satisfy this second divisibility condition.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.1, configuration graph discussion before Claim 4.4, p. 77,
<https://theory.cs.princeton.edu/complexity/book.pdf>, notes that a deterministic computation
that repeats a configuration loops forever. The passage does not contain these timing and reset
claims, which are the classical two-pointer cycle-detection analysis for a supplied lasso, not
an unconditional detection algorithm for termination. -/
theorem timing (mu period r : Nat) (positive : 0 < period) (speed : 0 < r) :
    (∀ t>0, atTime mu period t=atTime mu period ((r+1)*t) ↔ mu≤t ∧ period ∣ r*t) ∧
    (let t := first mu period
     0<t ∧ atTime mu period t=atTime mu period (2*t) ∧
       ∀ j>0, atTime mu period j=atTime mu period (2*j) → t≤j) ∧
    ∀ t>0, ∀ k, atTime mu period k=atTime mu period (t+k) ↔ mu≤k ∧ period ∣ t := by
  have shift (t k : Nat) (pos : 0<t) : atTime mu period k=atTime mu period (t+k) ↔
      mu≤k ∧ period ∣ t := by
    by_cases h : k<mu
    · by_cases j : t+k<mu <;> simp [atTime,h,j]; omega
    · have h' : ¬t+k<mu := by omega
      have sum : t+k-mu=(k-mu)+t := by omega
      simp only [atTime,ite_eq_right h,ite_eq_right h',Sum.inr.injEq,sum]
      rw [and_iff_right (by omega : mu≤k)]
      change Nat.ModEq period (k-mu) ((k-mu)+t) ↔ _
      exact Nat.left_modEq_add_iff
  have dbl (t : Nat) (pos : 0<t) : atTime mu period t=atTime mu period (2*t) ↔
      mu≤t ∧ period ∣ t := by simpa [two_mul] using shift t t pos
  let b := max 1 mu; let q := (b+period-1)/period
  have rem := Nat.mod_lt (b+period-1) positive; have decomp := Nat.mod_add_div (b+period-1) period
  change _+period*q=b+period-1 at decomp
  have low : b≤q*period := by rw [Nat.mul_comm]; omega
  have least (j : Nat) (hj : b≤j) (m : period ∣ j) : q*period≤j := by
    obtain ⟨a,rfl⟩ := m; rw [Nat.mul_comm]; apply Nat.mul_le_mul_left
    by_contra! lt; have le := Nat.mul_le_mul_left period (show a+1≤q by omega)
    rw [Nat.mul_add,Nat.mul_one] at le; omega
  refine ⟨?_,?_,fun t ht k => shift t k ht⟩
  · intro t ht; simpa [Nat.add_mul] using shift (r*t) t (Nat.mul_pos speed ht)
  · change 0<q*period ∧ _; have pos : 0<q*period := by dsimp [b] at low; omega
    refine ⟨pos,(dbl _ pos).2 ⟨le_trans (le_max_right ..) low,Nat.dvd_mul_left ..⟩,?_⟩
    intro j hj meet; obtain ⟨a,m⟩ := (dbl _ hj).1 meet; exact least _ (max_le hj a) m

end OrbitMeeting
