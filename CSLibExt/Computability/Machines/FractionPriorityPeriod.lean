/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Periodic instruction selection in ordered fraction programs -/

@[expose] public section
namespace FractionDispatch

/-- **Choose the first fraction applicable to a natural-number counter.**
Each pair stores the predecessors of its numerator and denominator, so both are positive
and no reduced-fraction convention is needed. Return the selected pair, not just its
output, so priority remains visible when two different instructions yield the same number.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.4, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This implements the
lecture's ordered applicability test for positive fractions. -/
def pick (program : List (Nat × Nat)) (n : Nat) :=
  program.find? fun (a,b) => decide (b+1 ∣ n*(a+1))

/-- **A common period for instruction selection.**
The product of the positive denominators is a convenient period, though not necessarily
the smallest. The empty program has period one. This period controls instruction choice;
the actual next counter generally changes when the input is increased by one period.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.4, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the period
used by the finite residue dispatch constructed here. -/
def period (p : List (Nat × Nat)) := (p.map (fun ab => ab.2+1)).prod

/-- **Lift one dispatch-table entry to all counters in its residue class.**
Write the input as $r+Dq$, with $D$ the denominator product. The selected instruction is
the same as at $r$. For a selected fraction $a/b$, the next value is the value at $r$
plus $q(D/b)a$. The unused residue classes halt immediately. This describes just one step;
it does not decide whether later iterations halt.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, §8.4, p. 5,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
first-applicable execution and attributes the language to Conway. J. H. Conway, *FRACTRAN: A
Simple Universal Programming Language for Arithmetic* (1987), §11, pp. 25–26 (not read;
unverified), notes that the selected fraction depends only on the input modulo a fixed number and
that the step therefore has an affine (Collatz) form; these are the periodic choice and the affine
update. Here the period is the product of the denominators. Integrality of $fN$ depends only on
the rational value $f$, so the statement also covers non-reduced input fractions. -/
theorem dispatch (p : List (Nat × Nat)) (r q : Nat) :
    pick p (r+period p*q)=pick p r ∧
    (pick p (r+period p*q)).map (fun ab => (r+period p*q)*(ab.1+1)/(ab.2+1)) =
      (pick p r).map (fun ab => r*(ab.1+1)/(ab.2+1)+q*(period p/(ab.2+1))*(ab.1+1)) := by
  have divides (ab : Nat × Nat) (h : ab ∈ p) : ab.2+1 ∣ period p := by
    exact List.dvd_prod (List.mem_map.mpr ⟨ab,h,rfl⟩)
  have same (l : List (Nat × Nat)) (sub : ∀ x ∈ l, x ∈ p) : pick l (r+period p*q)=pick l r := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨a,b⟩ := x; obtain ⟨k,hk⟩ := divides (a,b) (sub _ (by simp))
      have e : b+1 ∣ (r+period p*q)*(a+1) ↔ b+1 ∣ r*(a+1) := by
        have split : (r+period p*q)*(a+1)=r*(a+1)+(b+1)*(k*q*(a+1)) := by rw [hk]; ring
        rw [split]; exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right ..)).symm
      have tail := ih (fun x hx => sub x (by simp [hx]))
      by_cases ok : b+1 ∣ r*(a+1)
      · simp [pick,e,ok]
      · simpa [pick,List.find?_cons,e,ok] using tail
  have eq := same p (fun _ h => h); refine ⟨eq,?_⟩; rw [eq]
  cases h : pick p r with
  | none => rfl
  | some v =>
    obtain ⟨a,b⟩ := v; obtain ⟨k,hk⟩ := divides (a,b) (List.mem_of_find?_eq_some h)
    simp only [Option.map_some,Option.some.injEq]; rw [hk]
    have split : (r+((b+1)*k)*q)*(a+1)=r*(a+1)+(b+1)*(k*q*(a+1)) := by ring
    rw [split,Nat.add_mul_div_left _ _ (by omega)]; simp; ring

end FractionDispatch
