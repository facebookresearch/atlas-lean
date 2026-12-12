/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Balancing proposal weights for union counting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30. Vadhan counts DNF assignments through tagged
clause occurrences. This result varies the row weights, rather than the score at fixed weights,
and gives a global optimality certificate for the resulting count estimator.
-/

@[expose] public section
namespace MathlibExt.Probability.CoverMixtureBalanceCertificate
open Finset
variable {R I : Type*} [Fintype R] [Fintype I]

/-- **Point density of a row mixture.** A proposal first selects a row and then samples
one of its points. Each row may be uniform on its own subset, but the calculation allows
arbitrary nonnegative probability rows. The point space here is the covered union itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30. The DNF algorithm samples a witness row and a
satisfying assignment. Here row weights can be freely varied. -/
noncomputable def density (P : R → I → ℝ) (u : R → ℝ) (x : I) := ∑ r,u r*P r x

/-- **Row sensitivity at a proposal.** Sum the row probabilities weighted by the inverse
squares of the current point densities. This measures the first-order decrease in the
reciprocal-density second moment when additional proposal weight is put on that row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30. Vadhan fixes the row probabilities using
witness counts. The sensitivity refers to a different optimization over mixtures. -/
noncomputable def slope (P : R → I → ℝ) (u : R → ℝ) (r : R) := ∑ x,P r x/(density P u x)^2

/-- **Global certificate for a count mixture.** In a finite cover let two mixtures give
strictly positive density to every covered point. When sampling the point law, its reciprocal
density has mean the union size and second moment equal to the sum of inverse densities. An
exact comparison splits the change in second moment into a row-weight term and a nonnegative
quadratic remainder. If every row sensitivity is at most a common threshold attained on
all used rows, no positive rival probability mixture has smaller second moment; equality
requires identical point densities. For the counting interpretation the rows and both row
weight tables are probability laws; the displayed comparison uses only the stated mass and
positivity hypotheses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30. Theorem 2.34 estimates a DNF count via
witness sampling. This sufficient certificate varies the proposal itself; it is not an optimizer
for a fixed proposal's score. -/
theorem certify (P : R → I → ℝ) (u v : R → ℝ) (pu : ∀ x, 0 < density P u x)
    (pv : ∀ x, 0 < density P v x) (nv : ∀ r, 0 ≤ v r) (su : ∑ r, u r = 1) (sv : ∑ r, v r = 1) :
    let J := fun a ↦ ∑ x,1/density P a x
    let rem := ∑ x,(density P v x-density P u x)^2 / ((density P u x)^2*density P v x)
    (∑ x,density P u x*(1/density P u x))=Fintype.card I ∧
      J v-J u=(∑ r,(u r-v r)*slope P u r)+rem ∧
      (∀ c : ℝ,(∀ r,slope P u r ≤ c) → (∀ r,u r ≠ 0 → slope P u r=c) →
        J u ≤ J v ∧ (J u=J v ↔ ∀ x,density P u x=density P v x)) := by
  intro J rem
  have lin : (∑ x,(density P u x-density P v x)/(density P u x)^2)=∑ r,(u r-v r)*slope P u r := by
    have diff x : density P u x-density P v x=∑ r,(u r-v r)*P r x := by
      simp only [density,sub_mul,sum_sub_distrib]
    simp_rw [diff,sum_div]
    rw [sum_comm]; apply sum_congr rfl; intro r _; unfold slope; rw [mul_sum]
    apply sum_congr rfl; intro x _; ring
  have ex : J v-J u=(∑ r,(u r-v r)*slope P u r)+rem := by
    rw [← lin]; dsimp [J,rem]; rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl; intro x _; field_simp [(pu x).ne',(pv x).ne']; ring
  refine ⟨by simp [(pu _).ne'],ex,?_⟩
  intro c cap used
  have atU : (∑ r,u r*slope P u r)=c := by
    conv_lhs => arg 2; ext r; rw [show u r*slope P u r=u r*c by by_cases h : u r=0 <;> simp_all]
    rw [← sum_mul,su,one_mul]
  have atV : (∑ r,v r*slope P u r) ≤ c := calc
    _ ≤ ∑ r,v r*c := sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (cap r) (nv r)
    _ = c := by rw [← sum_mul,sv,one_mul]
  have linear : 0 ≤ ∑ r,(u r-v r)*slope P u r := by simp_rw [sub_mul,sum_sub_distrib,atU]; linarith
  have pos x : 0 ≤ (density P v x-density P u x)^2 / ((density P u x)^2*density P v x) := by
    exact div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (pv x).le)
  have nn : 0 ≤ rem := sum_nonneg fun x _ ↦ pos x
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro eq x; have z : rem=0 := by linarith
    have localZ := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ pos x)).mp z x (mem_univ _)
    have den : 0 < (density P u x)^2*density P v x := mul_pos (sq_pos_of_pos (pu x)) (pv x)
    have sq := (div_eq_zero_iff.mp localZ).resolve_right den.ne'
    nlinarith [sq_nonneg (density P u x-density P v x)]
  · intro all; dsimp [J]; simp_rw [all]

end MathlibExt.Probability.CoverMixtureBalanceCertificate
