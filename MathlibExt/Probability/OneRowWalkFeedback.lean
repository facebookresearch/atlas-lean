/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# One-row perturbations of transient payoffs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. Vadhan describes transition matrices for finite
walks. Off unit feedback, the payoff update is the Sherman–Morrison formula for a rank-one change:
J. Sherman and W. J. Morrison, Ann. Math. Statist. 20 (1949) 621 and 21 (1950) 124–127, and
M. S. Bartlett, Ann. Math. Statist. 22 (1951) 107–111 (not read; unverified). The singular
alternatives at unit feedback are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneRowWalkFeedback
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Change carried by one transition row.** For a marked state $a$ and a signed
row change $d$, the array is zero away from $a$. Adding it to a walk's transient table
changes only that state's transitions. A probabilistic interpretation requires the new
entries and row totals to remain admissible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. Vadhan describes transition rows of finite walks.
The perturbation model here is for a supplied transient system. -/
def update (a : I) (d : I → ℝ) : Matrix I I ℝ := fun i j ↦ if i=a then d j else 0

/-- **Payoff classification after a one-row change.** Suppose $G$ is a two-sided
inverse for $1-P$ on finitely many transient states. For a reward $b$ let $v=Gb$ and
$h$ be the column of $G$ at the changed state. New solutions have the form $v+zh$,
where $z$ equals the changed row applied to that solution. Off unit feedback there is
one solution; at unit feedback a solution exists precisely when the changed row kills
$v$, in which case every scalar $z$ gives a solution. These are algebraic statements
also for signed matrices; a singular changed system need not be transient.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36. The source introduces finite walk transition
matrices. The clause off unit feedback ($u\ne1$) is the Sherman–Morrison formula for a rank-one
change: J. Sherman and W. J. Morrison, Ann. Math. Statist. 20 (1949) 621 and 21 (1950) 124–127,
and M. S. Bartlett, Ann. Math. Statist. 22 (1951) 107–111 (not read; unverified). The
alternatives at unit feedback are proved here. -/
theorem solve (P G : Matrix I I ℝ) (a : I) (d b : I → ℝ)
    (l : (1 - P) * G = 1) (r : G * (1 - P) = 1) :
    let e := fun i ↦ if i=a then (1:ℝ) else 0; let v := G.mulVec b; let h := G.mulVec e
    let dot := fun x : I → ℝ ↦ ∑ j,d j*x j; let c := dot v; let u := dot h
    let candidate := fun z : ℝ ↦ v+z • h
    let ok := fun x ↦ (1-(P+update a d)).mulVec x=b
    (∀ x,ok x ↔ ∃ z,x=candidate z ∧ (1-u)*z=c) ∧
      (u ≠ 1 → ∀ x,ok x ↔ x=candidate (c/(1-u))) ∧
      (u=1 → ((∃ x,ok x) ↔ c=0) ∧ (c=0 → ∀ z,ok (candidate z))) := by
  classical
  intro e v h dot c u candidate ok
  have perturb x : (update a d).mulVec x=dot x • e := by
    funext i; by_cases hi : i=a <;> simp [Matrix.mulVec,dotProduct,update,e,dot,hi]
  have base x : ok x ↔ (1-P).mulVec x=b+dot x • e := by
    change (1-(P+update a d)).mulVec x=b ↔ _
    rw [show 1-(P+update a d)=(1-P)-update a d by abel,Matrix.sub_mulVec,perturb,sub_eq_iff_eq_add]
  have eval z : dot (candidate z)=c+u*z := by
    dsimp [dot,candidate,c,u]; simp only [mul_add,sum_add_distrib]
    congr 1; rw [sum_mul]; apply sum_congr rfl; intro j _; ring
  have classify x : ok x ↔ ∃ z,x=candidate z ∧ (1-u)*z=c := by
    constructor
    · intro hx; have hv := congrArg G.mulVec ((base x).mp hx)
      simp only [Matrix.mulVec_mulVec,r,Matrix.one_mulVec,Matrix.mulVec_add,
        Matrix.mulVec_smul] at hv
      have fixed : x=candidate (dot x) := hv
      refine ⟨dot x,fixed,?_⟩; have eq := congrArg dot fixed; rw [eval] at eq; linarith
    · rintro ⟨z,rfl,eq⟩; apply (base _).mpr; rw [eval,show c+u*z=z by linarith]
      dsimp only [candidate,v,h]
      simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
        l,Matrix.one_mulVec]
  refine ⟨classify,?_,?_⟩
  · intro ne x; have den : 1-u ≠ 0 := by intro eq; apply ne; linarith
    rw [classify]; constructor
    · rintro ⟨z,rfl,eq⟩; congr 1; apply (eq_div_iff den).mpr; linarith
    · intro eq; exact ⟨_,eq,by field_simp⟩
  · intro unit; constructor
    · constructor
      · rintro ⟨x,ok⟩; obtain ⟨z,_,eq⟩ := (classify x).mp ok; simpa [unit] using eq.symm
      · intro z; exact ⟨candidate 0,(classify _).mpr ⟨0,rfl,by simp [z]⟩⟩
    · intro zero z; exact (classify _).mpr ⟨z,rfl,by simp [unit,zero]⟩

end MathlibExt.Probability.OneRowWalkFeedback
