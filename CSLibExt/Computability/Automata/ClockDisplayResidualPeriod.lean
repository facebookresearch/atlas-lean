/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Residual phases of a periodically observed unary clock -/

@[expose] public section
namespace ClockPeriod

/-- **Advance an infinite stream of display readings by one tick.**
The initial reading is at offset zero. A phase is observed through its entire stream of
future readings, so the tick acts by discarding precisely one initial value.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.4, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
models an observer of the cyclic clock's output, not necessarily its full dial. -/
def tick {D : Type*} (s : Nat → D) (i : Nat) := s (i+1)

/-- **Measure the least positive return time of the whole display stream.**
Use Mathlib's minimal period of the shift map. If a positive mechanical circumference
returns every reading to its original value, the observable period is positive and divides
that circumference; it can be smaller for a display that hides some phase information.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.4, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
gives the effective cycle length of the observation map in the clock example. -/
noncomputable def period {D : Type*} (s : Nat → D) := Function.minimalPeriod tick s

/-- **Distinct residues of the least period have a separating future display reading.**
Let $m>0$ be a mechanical revolution length that repeats every reading. A shift by $d$
fixes all readings exactly when the minimal display period divides $d$. Two phases have
identical future streams exactly when they are congruent modulo that period. The period's
residue classes are all realized; different ones already differ at some tick before $m$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.4, pp. 6–7, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
text describes the 720-state clock. This is a quotient theorem for an arbitrary periodic
observation rather than a minimality claim for that particular dial. -/
theorem phases {D : Type*} (s : Nat → D) (m : Nat) (positive : 0 < m)
    (cycle : ∀ n, s (n + m) = s n) :
    0<period s ∧ period s ∣ m ∧
    (∀ d, (∀ i, s (i+d)=s i) ↔ period s ∣ d) ∧
    ∀ a b, (∀ i<m, s (i+a)=s (i+b)) ↔ a%(period s)=b%(period s) := by
  have shift (k : Nat) (v : Nat → D) (i : Nat) : tick^[k] v i=v (i+k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; change tick^[k] v (i+1)=_
                   rw [ih]; congr 1; omega
  have isP : Function.IsPeriodicPt tick m s := funext (fun i => (shift ..).trans (cycle i))
  have dv := isP.minimalPeriod_dvd
  have pos : 0<period s := Nat.pos_of_dvd_of_pos dv positive
  have modulus (n : Nat) : s (n%m)=s n := by
    induction n using Nat.strong_induction_on with
    | ind n ih => by_cases lt : n<m
                  · simp [Nat.mod_eq_of_lt lt]
                  · have h := ih (n-m) (by omega); rw [Nat.mod_eq_sub_mod (by omega : m≤n)]
                    have e := (cycle (n-m)).symm
                    exact h.trans (by simpa [Nat.sub_add_cancel (by omega : m≤n)] using e)
  refine ⟨pos,dv,?_,?_⟩
  · intro d; unfold period; rw [←Function.isPeriodicPt_iff_minimalPeriod_dvd]; constructor
    · intro h; exact funext (fun i => (shift ..).trans (h i))
    · intro h i; exact (shift ..).symm.trans (congrFun h i)
  · intro a b; have full : (∀ i<m, s (i+a)=s (i+b)) ↔ tick^[a] s=tick^[b] s := by
      constructor
      · intro h; funext i; rw [shift,shift]
        have wrap (n) : s (i%m+n)=s (i+n) := by
          rw [←modulus (i%m+n),←modulus (i+n),Nat.mod_add_mod]
        exact (wrap a).symm.trans ((h _ (Nat.mod_lt _ positive)).trans (wrap b))
      · intro h i _; simpa [shift] using congrFun h i
    rw [full,←Function.iterate_mod_minimalPeriod_eq (f:=tick) (x:=s) (n:=a),
      ←Function.iterate_mod_minimalPeriod_eq (f:=tick) (x:=s) (n:=b)]
    exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)

end ClockPeriod
