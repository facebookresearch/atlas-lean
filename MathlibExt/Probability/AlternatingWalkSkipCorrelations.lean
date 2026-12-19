/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Alternating walk correlations with a skipped step

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk transitions, p. 36. Vadhan describes walk evolution by transition matrices.
The alternating sign-increment experiment and its identification threshold are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AlternatingWalkSkipCorrelations

/-- **Expected consecutive sign product from a hidden starting phase.** Conditional
on its phase a sign walk has independent multipliers, whose means alternate between
$a$ and $b$. With probability $p$ the first mean is $a$. This correlation also equals
the expected product of the initial and final signs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk transitions, p. 36. Vadhan composes walk transitions. The hidden-phase sign
experiment is defined here. -/
def lag (a b p : ℝ) (n : ℕ) := (a*b)^(n/2)*(if n%2=0 then 1 else p*a+(1-p)*b)

/-- **One skipped-step correlation resolves the ambiguity of all endpoint lags.**
For two increasing pairs of positive sign means below one and interior phase weights,
all consecutive correlations agree exactly when the one-step means and the products
of the phase means agree. Distinct interior parameters can meet both conditions.
Adding the expected product of the first and third sign increments identifies all
three parameters, without observing the phase or the individual increments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, random-walk transitions, p. 36. Vadhan describes multistep walks through their
transitions. The additional same-phase statistic and its identification guarantee are proved
here. -/
theorem identify (a b p A B P : ℝ) (ab : a < b) (AB : A < B)
    (aa : 0 < a) (pp : 0 < p ∧ p < 1) :
    let avg := fun x y t : ℝ ↦ t*x+(1-t)*y
    let skip := fun x y t : ℝ ↦ t*x^2+(1-t)*y^2
    ((∀ n,lag a b p n=lag A B P n) ↔ avg a b p=avg A B P ∧ a*b=A*B) ∧
    (((∀ n,lag a b p n=lag A B P n) ∧ skip a b p=skip A B P) ↔ a=A ∧ b=B ∧ p=P) ∧
    ∀ n,lag (1/4) (3/4) (5/8) n=lag (3/8) (1/2) (1/2) n := by
  intro avg skip
  have clock : (∀ n,lag a b p n=lag A B P n) ↔ avg a b p=avg A B P ∧ a*b=A*B := by
    constructor
    · intro h; exact ⟨by simpa [lag,avg] using h 1,by simpa [lag] using h 2⟩
    · rintro ⟨h,k⟩ n; dsimp only [avg] at h; simp only [lag,k,h]
  refine ⟨clock,?_,?_⟩
  · rw [clock]; constructor
    · rintro ⟨⟨m,prod⟩,v⟩; have pos : 0<avg a b p :=
        add_pos (mul_pos pp.1 aa) (mul_pos (sub_pos.mpr pp.2) (aa.trans ab))
      have id x y t : skip x y t+x*y=(x+y)*avg x y t := by dsimp [skip,avg]; ring
      have sum : a+b=A+B := by
        apply mul_right_cancel₀ pos.ne'; have h := id a b p; have k := id A B P; rw [← m] at k
        linear_combination -h+k+prod+v
      have root : (a-A)*(a-B)=0 := by linear_combination a*sum-prod
      rcases mul_eq_zero.mp root with eq|eq
      · have h := sub_eq_zero.mp eq; subst A; have k : b=B := by linarith
        subst B; refine ⟨rfl,rfl,?_⟩; apply mul_right_cancel₀ (sub_ne_zero.mpr ab.ne)
        dsimp [avg] at m; linear_combination m
      · have := sub_eq_zero.mp eq; linarith
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl⟩
  · intro n; dsimp only [lag]; norm_num

end MathlibExt.Probability.AlternatingWalkSkipCorrelations
