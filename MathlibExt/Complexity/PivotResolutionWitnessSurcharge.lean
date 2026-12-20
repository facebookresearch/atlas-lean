/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Eliminating a CNF pivot without losing track of model counts -/

@[expose] public section
namespace PivotElim

/-- **Evaluate the three groups of clauses after fixing the residual assignment and the pivot.**
$U$ collects unaffected clauses. Entries of $P$ are the disjunctions remaining from clauses
that contain the positive pivot; $N$ plays the same role for negative occurrences. Clauses
that contain both the pivot and its negation are left out of $P$ and $N$.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, (6.6) and the definition of satisfiable, p. 217,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This groups the
source's conjunctive literal tests by one chosen variable. -/
def holds {X : Type*} (U : X → Bool) (P N : List (X → Bool)) (x : X) (z : Bool) :=
  U x && (P.all (fun p => z || p x)) && (N.all (fun n => !z || n x))

/-- **The projected test conjoins all opposite-sign residual-clause resolvents.**
Every positive-pivot residual must be compatible with every negative-pivot residual.
The untouched part is retained. If either group is empty there are no pair constraints.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, (6.6) and the definition of satisfiable, p. 217,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This one-pivot
projection is the Davis–Putnam resolution step: M. Davis and H. Putnam, *A computing procedure
for quantification theory*, J. ACM 7(3), 1960, 201–215 (not read; unverified), stated here for
abstract residual tests. -/
def projected {X : Type*} (U : X → Bool) (P N : List (X → Bool)) (x : X) :=
  U x && P.all (fun p => N.all (fun n => p x || n x))

private theorem card {Y : Type*} [Fintype Y] (b : Y → Bool) :
    (Finset.univ.filter (fun y => b y=true)).card=∑ y,(b y).toNat := by
  simp only [Bool.toNat]; simp

/-- **The exact excess over the projected model count is the number of doubly extendible rows.**
For a finite family of residual assignments, a row passes the projected test exactly when
it has at least one working pivot value. Count the original models by trying both bits:
the projected count pays once per nonempty row, with one additional unit exactly when all
residual clauses already hold without help from the pivot. This includes repeated clauses
and the case where a polarity has no clauses.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.1, (6.6) and the definition of satisfiable, p. 217,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines
satisfiability for conjunctions of three-literal clauses, which these declarations generalize to
arbitrary clause tests. The first conjunct is the Davis–Putnam variable-elimination step:
M. Davis and H. Putnam, *A computing procedure for quantification theory*, J. ACM 7(3), 1960,
201–215 (not read; unverified), stated here for abstract residual tests. The exact auxiliary
multiplicity correction is derived here, not a claim about a parsimonious reduction. -/
theorem count {X : Type*} [Fintype X] (U : X → Bool) (P N : List (X → Bool)) :
    (∀ x, projected U P N x=true ↔ ∃ z, holds U P N x z=true) ∧
    (Finset.univ.filter (fun p : X × Bool => holds U P N p.1 p.2)).card=
      (Finset.univ.filter (fun x => projected U P N x)).card+
      (Finset.univ.filter (fun x => U x && P.all (· x) && N.all (· x))).card := by
  classical
  have rule (x : X) : projected U P N x=(U x && (P.all (· x) || N.all (· x))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [projected,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
      and_congr_right_iff]; intro _
    constructor
    · intro all; by_cases hp : ∀ p ∈ P, p x=true
      · exact Or.inl hp
      · push Not at hp; obtain ⟨p,hp,fail⟩ := hp
        exact Or.inr (fun n hn => (all p hp n hn).resolve_left (by grind))
    · rintro (hp|hn) p pm n nm
      · exact Or.inl (hp p pm)
      · exact Or.inr (hn n nm)
  have arms (x : X) : holds U P N x false=(U x && P.all (· x)) ∧
      holds U P N x true=(U x && N.all (· x))  := by
    have yes : (P.all (fun _ => true))=true := List.all_eq_true.mpr (by simp)
    simp [holds,yes]
  have part (x : X) : (holds U P N x false).toNat+(holds U P N x true).toNat=
      (projected U P N x).toNat+(U x && P.all (· x) && N.all (· x)).toNat := by
    rw [rule,(arms x).1,(arms x).2]; cases U x <;> cases P.all (· x) <;> cases N.all (· x) <;> rfl
  refine ⟨?_,?_⟩
  · intro x; rw [rule]; simp [Bool.exists_bool,(arms x).1,(arms x).2]; tauto
  · rw [card,card,card,Fintype.sum_prod_type,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro x _; simpa [Fintype.sum_bool,Nat.add_comm] using part x

end PivotElim
