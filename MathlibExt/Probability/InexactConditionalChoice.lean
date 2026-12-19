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
# Conditional expectations with uncertain scores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.1–3.4.2, Algorithms 3.16–3.17, pp. 59–61. Vadhan compares exact conditional expectations and
illustrates this by MaxCut. The adaptive error accounting and matching local examples here are
derived independently.
-/

@[expose] public section
namespace MathlibExt.Probability.InexactConditionalChoice
open Finset
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- **Penalty for comparing uncertain children.** Suppose the reported value minus the true
conditional value lies in the interval $[l_i,u_i]$. Relative to selecting child $c$, the
possible excess for child $i$ is at most $u_c-l_i$. The chosen child contributes exactly zero.
Weight those cross-child bounds by their nominal probabilities. Common score offsets cancel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.1–3.4.2, Algorithms 3.16–3.17, pp. 59–61. Vadhan compares exact conditional expectations.
The signed asymmetric comparison penalty is derived here. -/
noncomputable def penalty (p l u : B → ℝ) (c : B) := ∑ i ∈ univ.erase c, p i*(u c-l i)

/-- **Sharp one-step guarantee.** On a finite branch space with nonnegative unit-sum weights,
fix any child with maximal reported score. If errors at every child are between the given
lower and upper bounds, the true mean minus the chosen true value is at most the penalty.
For any nonempty error intervals this bound is attained by a constant reported table and
suitable true scores, with ties resolved in favor of the specified child.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.1–3.4.2, Algorithms 3.16–3.17, pp. 59–61. The source proves no loss for exact conditional
choices. The sharp interval error for arbitrary branch weights is proved here. -/
theorem sharp (p l u : B → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hl : ∀ i, l i ≤ u i) (c : B) :
    IsGreatest {g | ∃ v s : B → ℝ, (∀ i, l i ≤ s i-v i ∧ s i-v i ≤ u i) ∧
      (∀ i, s i ≤ s c) ∧ g = (∑ i, p i*v i)-v c} (penalty p l u c) := by
  have diff (v : B → ℝ) : (∑ i, p i*v i)-v c = ∑ i ∈ univ.erase c, p i*(v i-v c) := by
    have e : (∑ i, p i*(v i-v c)) = (∑ i, p i*v i)-v c := by
      simp_rw [mul_sub,sum_sub_distrib,← sum_mul,h1,one_mul]
    rw [← e,← sum_erase_add univ _ (mem_univ c)]; simp
  let v := fun i ↦ if i=c then -u c else -l i
  refine ⟨⟨v,fun _ ↦ 0,?_,fun _ ↦ le_rfl,?_⟩,?_⟩
  · intro i; by_cases e : i=c <;> simp [v,e,hl]
  · rw [diff]; unfold penalty; apply sum_congr rfl; intro i hi
    simp only [v,ite_eq_right (ne_of_mem_erase hi),ite_true]; ring
  · rintro _ ⟨z,s,h,best,rfl⟩; rw [diff]; apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i); linarith [(h i).1,(h c).2,best i]

/-- **Chosen history and its cumulative allowance.** Follow the chosen child at each
history for a fixed number of steps. Return the resulting history (most recent choice first)
and the sum of the actual local penalties along it. Probabilities and tolerances may adapt
to the past.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.1–3.4.2, Algorithms 3.16–3.17, pp. 59–61. The source fixes bits by conditional expectation.
This path records unequal branch-specific error intervals. -/
noncomputable def path (p l u : List B → B → ℝ) (c : List B → B) : ℕ → List B → List B × ℝ
  | 0,h => (h,0)
  | n+1,h => let a := c h; let z := path p l u c n (a::h); (z.1,penalty (p h) (l h) (u h) a + z.2)

/-- **Deterministic leaf value with pathwise error control.** At each history of a finite
branching tree assume true scores average to the parent, child weights form a law, interval
reports hold and the indicated choice maximizes the report. The leaf reached in $n$ steps
has true value at least the initial value minus its cumulative penalty. No uniform estimate
accuracy, independent draws, or sampling of an actual path is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4.1–3.4.2, Algorithms 3.16–3.17, pp. 59–61. The book uses exact conditional values for
derandomization. This accumulated asymmetric approximation guarantee is proved here. -/
theorem guarantee (p l u : List B → B → ℝ) (v : List B → ℝ) (s : List B → B → ℝ)
    (c : List B → B) (hp : ∀ h i, 0 ≤ p h i) (h1 : ∀ h, ∑ i, p h i = 1)
    (hm : ∀ h, (∑ i, p h i * v (i :: h)) = v h)
    (he : ∀ h i, l h i ≤ s h i - v (i :: h) ∧ s h i - v (i :: h) ≤ u h i)
    (hs : ∀ h i, s h i ≤ s h (c h)) (n : ℕ) (h : List B) :
    let z := path p l u c n h; v h ≤ v z.1 + z.2 := by
  induction n generalizing h with
  | zero => simp [path]
  | succ n ih =>
    have z := (sharp (p h) (l h) (u h) (hp h) (h1 h) (fun i ↦ (he h i).1.trans (he h i).2)
      (c h)).2 ⟨(fun i ↦ v (i::h)),s h,he h,hs h,rfl⟩
    rw [hm h] at z; have e := ih (c h::h); dsimp only [path] at e ⊢; linarith

end MathlibExt.Probability.InexactConditionalChoice
