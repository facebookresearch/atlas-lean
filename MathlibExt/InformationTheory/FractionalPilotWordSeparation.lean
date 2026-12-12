/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Fractional-linear changes of evaluation labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root counting, p. 14; §5.1, polynomial evaluation words, pp. 139–140. Vadhan uses
polynomial root counts and evaluation words. The common output recoding, pilot deduction and
affine exception are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FractionalPilotWordSeparation
open Polynomial Finset
variable {F : Type*} [Field F] [DecidableEq F]

/-- **Cleared agreement check under one global fractional recoding.** The output
of the first message is transformed by $z\mapsto(az+b)/(cz+d)$. The second message has
ordinary finite labels, so a pole cannot register as a match when the determinant is nonzero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root counting, p. 14; §5.1, polynomial evaluation words, pp. 139–140. Vadhan
encodes messages by polynomial values. The fractional label comparison is defined here. -/
noncomputable def check (p q : F[X]) (a b c d : F) := (C c*p+C d)*q-(C a*p+C b)

/-- **A nonaffine fractional change has an exact agreement degree cost.** For two
nonconstant polynomial messages and an invertible fractional-linear recoding, agreement
at a site is equivalent to vanishing of the cleared check. If the denominator slope is
nonzero its degree is the sum of the two message degrees. Any already-matched pilot sites
therefore reduce the remaining agreement budget one for one. Identical vanishing is possible
only for an affine change, and then exactly for the corresponding affine pair of messages.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root counting, p. 14; §5.1, polynomial evaluation words, pp. 139–140. Vadhan
bounds roots of nonzero polynomials and measures evaluation-word separation. The degree identity,
poles and pilot budget for a fractional recoding are proved here. -/
theorem separate (p q : F[X]) (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (a b c d : F) (inv : a * d - b * c ≠ 0) (S T : Finset F) :
    let Z := check p q a b c d
    let hit := fun x ↦ c*p.eval x+d≠0 ∧ q.eval x=(a*p.eval x+b)/(c*p.eval x+d)
    (∀ x,hit x ↔ Z.eval x=0) ∧ (Z=0 ↔ c=0 ∧ C d*q=C a*p+C b) ∧
      (c≠0 → Z.natDegree=p.natDegree+q.natDegree ∧
        (T ⊆ S.filter hit → ((S.filter hit) \ T).card+T.card ≤ p.natDegree+q.natDegree)) := by
  classical
  intro Z hit
  have eval x : Z.eval x=(c*p.eval x+d)*q.eval x-(a*p.eval x+b) := by simp [Z,check]
  have equival x : hit x ↔ Z.eval x=0 := by
    rw [eval]; constructor
    · rintro ⟨nz,e⟩; have h := (eq_div_iff nz).mp e; linear_combination h
    · intro e; have nz : c*p.eval x+d≠0 := by
        intro z; rw [z,zero_mul,zero_sub,neg_eq_zero] at e
        exact inv (by linear_combination a*z-c*e)
      exact ⟨nz,(eq_div_iff nz).mpr (by linear_combination e)⟩
  have pn : p≠0 := by rintro rfl; simp at hp
  have qn : q≠0 := by rintro rfl; simp at hq
  have deg (nc : c≠0) : Z.natDegree=p.natDegree+q.natDegree := by
    have first : (C c*p+C d).natDegree=p.natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul nc]
      simpa only [natDegree_C,natDegree_C_mul nc] using hp
    have nz : C c*p+C d≠0 := by intro z; rw [z,natDegree_zero] at first; omega
    have top := natDegree_mul nz qn
    have low : (C a*p+C b).natDegree ≤ p.natDegree := by
      apply (natDegree_add_le _ _).trans; apply max_le
      · by_cases z : a=0; · simp [z]
        rw [natDegree_C_mul z]
      · simp
    dsimp only [Z,check]; rw [natDegree_sub_eq_left_of_natDegree_lt,top,first]; omega
  refine ⟨equival,⟨?_,?_⟩,?_⟩
  · intro z; have cz : c=0 := by by_contra ne; have h := deg ne; rw [z,natDegree_zero] at h; omega
    exact ⟨cz,by simpa [Z,check,cz,sub_eq_zero] using z⟩
  · rintro ⟨cz,e⟩; simp [Z,check,cz,e]
  · intro nc; refine ⟨deg nc,?_⟩; intro sub
    have nz : Z≠0 := by intro z; have h := deg nc; rw [z,natDegree_zero] at h; omega
    have roots : (S.filter hit).val ⊆ Z.roots := by
      intro x hx; exact (mem_roots nz).mpr ((equival x).mp (mem_filter.mp hx).2)
    rw [card_sdiff_add_card_eq_card sub,← deg nc]; exact card_le_degree_of_subset_roots roots

end MathlibExt.InformationTheory.FractionalPilotWordSeparation
