/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # A pairwise count for the second moment of clause failures -/

@[expose] public section
namespace ClauseMoment

/-- **The allowed falsifying values at a coordinate are both bits or one specified bit.**
An absent variable places no demand on a falsifying assignment. A normalized clause
contains no complementary pair; empty clauses correspond to entirely unspecified patterns.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.2, MAX 3SAT random-assignment argument, p. 355,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This presents the falsifying
assignments of a clause as a coordinate box. -/
def allowed : Option Bool → Finset Bool
  | none => Finset.univ | some b => {b}

/-- **Count simultaneous failures by multiplying the coordinate intersection sizes.**
A conflicting pair forces a zero factor, a shared free position gives two, and any
compatible position fixed by at least one clause gives one. Reusing a clause is permitted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.2, MAX 3SAT random-assignment argument, p. 355,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book counts failures of a single
random clause test. This treats two tests. -/
def pairCount {V : Type*} [Fintype V] (a b : V → Option Bool) :=
  ∏ v, ((allowed (a v)) ∩ (allowed (b v))).card

/-- **Summing the squared failure score over assignments is exactly a sum over clause pairs.**
For any finite indexed family of normalized clauses, sum their pair counts over all
ordered index pairs, diagonal included. This gives the unnormalized second moment for
uniform assignments. Each compatible pair contributes a power of two with exponent the
number of variables absent from both; incompatible pairs have no common falsification.
Distinct indices can represent the same clause without merging their contributions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.2, MAX 3SAT random-assignment argument, p. 355,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text averages the number of
satisfied three-literal clauses. The exact second-moment expression below counts simultaneous
failures for general widths. -/
theorem moment {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] (C : I → V → Option Bool) :
    let box := fun i => Fintype.piFinset (fun v => allowed (C i v))
    let score := fun (x : V → Bool) => (Finset.univ.filter (fun i => x ∈ box i)).card
    (∑ x, score x^2)=(∑ i, ∑ j, pairCount (C i) (C j)) ∧
    ∀ i j, pairCount (C i) (C j)=
      if ∃ v, ∃ a b, C i v=some a ∧ C j v=some b ∧ a≠b then 0
      else 2^(Finset.univ.filter (fun v => C i v=none ∧ C j v=none)).card := by
  classical
  intro box score
  have card (i j : I) : ((box i) ∩ (box j)).card=pairCount (C i) (C j) := by
    have eq : box i ∩ box j=Fintype.piFinset (fun v => allowed (C i v) ∩ allowed (C j v)) := by
      ext x; simp [box,Fintype.mem_piFinset,forall_and]
    rw [eq,Fintype.card_piFinset]; rfl
  let bit := fun (x : V → Bool) (i : I) => if x ∈ box i then 1 else 0
  have cnt (x : V → Bool) : score x=∑ i, bit x i := by simp [score,bit]
  have both (i j : I) : (∑ x, bit x i*bit x j)=pairCount (C i) (C j) := by
    rw [←card]; simp [bit,Finset.inter_comm]
  constructor
  · simp_rw [cnt,pow_two,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _; rw [Finset.sum_comm]; simp_rw [both]
  · intro i j; split
    · rename_i conf; obtain ⟨v,a,b,ha,hb,ne⟩ := conf; apply Finset.prod_eq_zero (Finset.mem_univ v)
      simp [allowed,ha,hb,ne]
    · rename_i comp
      have each (v : V) : ((allowed (C i v)) ∩ (allowed (C j v))).card=
          (if C i v=none ∧ C j v=none then 2 else 1) := by
        cases a : C i v <;> cases b : C j v <;> simp [allowed]
        grind
      simp [pairCount,each,Finset.prod_ite]

end ClauseMoment
