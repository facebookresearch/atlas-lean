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
# Squared polynomial evaluations with structured background

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan encodes a polynomial by its
values. The nonlinear readout, bounded-degree nuisance and sharp recovery threshold are proved
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SquaredEvaluationDriftThreshold
open Polynomial
variable {F : Type*} [Field F]

/-- **Squared evaluation with an additive background polynomial.** The message and
background are evaluated at the same named site. The sign of the message is therefore
unobservable even with no background and any number of exact measurements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates message polynomials.
The square-law observation with a polynomial background is defined here. -/
def report (p b : F[X]) (x : F) := (p.eval x)^2+b.eval x

/-- **A background below the message degree cannot disguise a different squared word.**
Let two be nonzero in the field. Bound both message degrees by $d$ and both background
degrees by $r$ strictly below the reference message degree. On more than $2d$ distinct
agreement sites the messages must agree up to a global sign and the backgrounds must
agree. At every positive degree a background of that same degree bound permits distinct
nonopposite messages to give identical readings at all field points.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan separates evaluation words with
a polynomial degree bound. The nuisance threshold and boundary examples for square-law readings
are proved here. -/
theorem threshold (two : (2 : F) ≠ 0) (p q b c : F[X]) (r d : ℕ)
    (bp : p.natDegree ≤ d) (bq : q.natDegree ≤ d) (bb : b.natDegree ≤ r) (bc : c.natDegree ≤ r)
    (high : r < p.natDegree) (S : Finset F) (many : 2 * d < S.card) :
    ((∀ x∈S,report p b x=report q c x) ↔ (p=q ∨ p= -q) ∧ b=c) ∧
    ∀ k : ℕ,0 < k → ∃ u v e : F[X],u.natDegree=k ∧ v.natDegree=k ∧ e.natDegree ≤ k ∧
      u≠v ∧ u≠ -v ∧ ∀ x,report u e x=report v 0 x := by
  constructor
  · constructor
    · intro all
      have D (P B : F[X]) (h : P.natDegree ≤ d) (k : B.natDegree ≤ r) :
          (P^2+B).natDegree ≤ 2*d := by
        apply (natDegree_add_le ..).trans; rw [natDegree_pow]; omega
      have E : p^2+b=q^2+c := eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:F))
        Subtype.val_injective (fun i ↦ by simpa [report] using all i i.property)
        (by simpa using (max_le (D _ _ bp bb) (D _ _ bq bc)).trans_lt many)
      have factor : (p-q)*(p+q)=c-b := by linear_combination E
      by_cases h : p-q=0 ∨ p+q=0
      · have same : p=q ∨ p= -q := h.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
        exact ⟨same,by rcases same with e|e <;> rw [e] at E <;> linear_combination E⟩
      · push Not at h; have small := (natDegree_sub_le c b).trans (max_le bc bb)
        rw [← factor,natDegree_mul h.1 h.2] at small
        have add : (p-q)+(p+q)=C (2:F)*p := by rw [C_ofNat 2]; ring
        have lim := natDegree_add_le (p-q) (p+q); rw [add,natDegree_C_mul two] at lim; omega
    · rintro ⟨e|e,rfl⟩ i _ <;> simp [e,report]
  · intro k pos; let u : F[X] := X^k
    refine ⟨u,u+1,C (2:F)*u+1,by simp [u],?_,?_,?_,?_,?_⟩
    · rw [natDegree_add_eq_left_of_natDegree_lt]; · simp [u]
      simp [u,pos]
    · apply (natDegree_add_le ..).trans; simp [u,natDegree_C_mul two]
    · intro e; have z : (1:F[X])=0 := by linear_combination -e
      exact one_ne_zero z
    · intro e; have a : C (2:F)*u= -1 := by rw [C_ofNat 2]; linear_combination e
      have z := congrArg natDegree a; rw [natDegree_C_mul two] at z; simp [u] at z; omega
    · intro x; simp [report]; ring

end MathlibExt.InformationTheory.SquaredEvaluationDriftThreshold
