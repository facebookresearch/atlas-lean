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
# Winner probabilities with uniform tie breaking

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.2.3, independent repetitions, pp.
22–23. Vadhan samples and repeats random trials. The winner comparison here is for independent
success marks with uniform tie breaking; it is not a race with replacement or a fixed priority
rule.
-/

@[expose] public section
namespace MathlibExt.Probability.UniformSuccessRaceOrder
open Finset

/-- **Expected reward after marking the remaining arms.** Independently mark each
listed Bernoulli arm. Start with $k$ successes already counted and evaluate the supplied
terminal score at the final count. This recursion allows unequal success probabilities
without introducing any order preference between successful arms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.2.3, independent repetitions,
pp. 22–23. Vadhan uses independent finite trials. Here the count of the other successes controls
the amount of a uniformly divided winner prize. -/
noncomputable def reward : List ℝ → ℕ → (ℕ → ℝ) → ℝ
  | [],k,f => f k
  | p::ps,k,f => (1-p)*reward ps k f+p*reward ps (k+1) f

/-- **Winner mass for a distinguished arm.** With success probability $a$, the first
arm must succeed; the other distinguished arm succeeds with probability $b$. With $k$
other successful arms the first receives a share $1/(k+1)$ or $1/(k+2)$ respectively.
Choosing uniformly among successes is the same as taking the first in a uniform random
priority ordering independent of the marks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.2.3, independent repetitions,
pp. 22–23. The source studies independent sampling. This success-and-share rule counts the
marginal probability of being chosen, not merely of succeeding. -/
noncomputable def win (a b : ℝ) (ps : List ℝ) := reward ps 0 fun k ↦
  a*((1-b)/((k:ℝ)+1)+b/((k:ℝ)+2))

/-- **Strict order and quantitative difference of the winner probabilities.** For
independent heterogeneous marks with probabilities in the unit interval, the two possible
distinguished winners have raw probability difference $(a-b)$ times the expected reciprocal
of one plus the number of other successes. The multiplier lies between $1/(n+1)$ and one,
where $n$ counts the other arms. Thus ties and strict order agree exactly with those of the
input probabilities. Dividing by any common positive return mass preserves that order;
the displayed normalization uses the complement of the all-failure mass. The algebraic
comparison does not itself require the two distinguished parameters to be probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.2.3, independent repetitions,
pp. 22–23. Vadhan discusses probabilities of independent outcomes. This cancellation removes the
event where both compared arms succeed and gives an exact ranking in a finite race. -/
theorem compareArms (a b : ℝ) (ps : List ℝ) (valid : ∀ p ∈ ps, p ∈ Set.Icc (0 : ℝ) 1) :
    let W := reward ps 0 (fun k ↦ 1/((k:ℝ)+1))
    let returned := 1-(1-a)*(1-b)*((ps.map (fun p ↦ 1-p)).prod)
    win a b ps-win b a ps=(a-b)*W ∧ 1/((ps.length:ℝ)+1) ≤ W ∧ W ≤ 1 ∧
      (win a b ps < win b a ps ↔ a < b) ∧ (win a b ps=win b a ps ↔ a=b) ∧
      (0<returned → (win a b ps/returned < win b a ps/returned ↔ a<b)) := by
  intro W returned
  have diff k : reward ps k (fun n ↦ a*((1-b)/((n:ℝ)+1)+b/((n:ℝ)+2)))-
      reward ps k (fun n ↦ b*((1-a)/((n:ℝ)+1)+a/((n:ℝ)+2)))=
      (a-b)*reward ps k (fun n ↦ 1/((n:ℝ)+1)) := by
    induction ps generalizing k with
    | nil => dsimp [reward]; ring
    | cons p l ih =>
      have h := ih (fun x hx ↦ valid x (by simp [hx])) k
      have h' := ih (fun x hx ↦ valid x (by simp [hx])) (k+1)
      simp only [reward]; linear_combination (1-p)*h+p*h'
  have bounds (l : List ℝ) (ok : ∀ p ∈ l,p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
      1/((k:ℝ)+l.length+1) ≤ reward l k (fun n ↦ 1/((n:ℝ)+1)) ∧
      reward l k (fun n ↦ 1/((n:ℝ)+1)) ≤ 1/((k:ℝ)+1) := by
    induction l generalizing k with
    | nil => simp [reward]
    | cons p l ih =>
      have hp := ok p (by simp)
      have tail : ∀ x ∈ l,x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ok x (List.mem_cons_of_mem _ hx)
      obtain ⟨x,y⟩ := ih tail k; obtain ⟨u,v⟩ := ih tail (k+1)
      simp only [Nat.cast_succ,List.length_cons,reward] at *
      have left : 1/((k:ℝ)+(l.length+1)+1) ≤ 1/((k:ℝ)+l.length+1) := by
        apply one_div_le_one_div_of_le <;> first | positivity | linarith
      have right : 1/((k:ℝ)+1+1) ≤ 1/((k:ℝ)+1) := by
        apply one_div_le_one_div_of_le <;> first | positivity | linarith
      rw [show (k:ℝ)+1+l.length+1=k+(l.length+1)+1 by ring] at u
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left (left.trans x) (sub_nonneg.mpr hp.2),
          mul_le_mul_of_nonneg_left u hp.1]
      · nlinarith [mul_le_mul_of_nonneg_left y (sub_nonneg.mpr hp.2),
          mul_le_mul_of_nonneg_left (v.trans right) hp.1]
  obtain ⟨low,up⟩ := bounds ps valid 0; simp only [Nat.cast_zero,zero_add,one_div_one] at low up
  have eq : win a b ps-win b a ps=(a-b)*W := diff 0
  have pos : 0<W := lt_of_lt_of_le (by positivity) low
  have order : win a b ps < win b a ps ↔ a<b := by
    constructor
    · intro h; by_contra! no; nlinarith [mul_nonneg (sub_nonneg.mpr no) pos.le]
    · intro h; nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) pos]
  exact ⟨eq,low,up,order,by rw [← sub_eq_zero,eq,mul_eq_zero]; simp [pos.ne',sub_eq_zero],
    fun ret ↦ (div_lt_div_iff_of_pos_right ret).trans order⟩

end MathlibExt.Probability.UniformSuccessRaceOrder
