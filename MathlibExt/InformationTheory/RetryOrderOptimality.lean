/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory

/-- **Ordering independent retransmission attempts by cost per success.**
A packet has a finite list of attempts. Attempt $i$ costs $c_i$ when made and succeeds
with probability $p_i$ independently of previous outcomes. Stop at the first success or
when the list is exhausted. Among all permutations of the same list, ordering by increasing
$c_i/p_i$ minimizes expected cost, without changing the probability of exhausting the list.
The cross-product comparison also works for zero probabilities. Interchanging adjacent
attempts changes the local expected cost by exactly $c_i p_j-c_j p_i$, irrespective of
the continuation. Repeated attempt types and ties are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.30, pp. 468–469, considers packet retransmission after a detected
error. Ordering by increasing ratio of cost to success probability is the classical least-cost
testing order (L. Mitten, *An analytic solution to the least cost testing sequence problem*,
Journal of Industrial Engineering 11(1), 1960 (not read; unverified); R. Butterworth, *Some
Reliability Fault-Testing Models*, Operations Research 20(2), 1972 (not read; unverified)), as
recalled in B. Harris, V. Nagarajan and R. Tan, *Sequential Testing with Subadditive Costs*,
arXiv:2501.18010, Section 1.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem retry_order_optimality {A : Type*} (p c : A → ℝ) (hp : ∀ a, p a ≤ 1) :
    let E := fun xs : List A => xs.foldr (fun a z => c a + (1-p a)*z) 0
    let fail := fun xs : List A => (xs.map (fun a => 1-p a)).prod
    let before := fun a b => c a*p b ≤ c b*p a
    (∀ a b tail, E (a :: b :: tail) - E (b :: a :: tail) = c a*p b - c b*p a) ∧
      ∀ xs ys, xs.Pairwise before → xs.Perm ys → E xs ≤ E ys ∧ fail xs = fail ys := by
  intro E fail before
  have swap a b tail : E (a :: b :: tail) - E (b :: a :: tail) = c a*p b - c b*p a := by
    simp [E,List.foldr]; ring
  have pull (a : A) (pre post : List A) (h : ∀ b ∈ pre, before a b) :
      E (a :: (pre ++ post)) ≤ E (pre ++ a :: post) := by
    induction pre with
    | nil => exact le_rfl
    | cons b bs ih =>
      have ab : c a*p b ≤ c b*p a := h b (by simp)
      have first := swap a b (bs++post)
      have rest := ih (fun x hx => h x (by simp [hx]))
      calc
        _ ≤ E (b :: a :: (bs++post)) := by simpa using (show E (a::b::(bs++post)) ≤ _ by linarith)
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left rest (sub_nonneg.mpr (hp b))) _
  refine ⟨swap,?_⟩; intro xs ys sorted perm
  refine ⟨?_,(perm.map _).prod_eq⟩
  induction xs generalizing ys with
  | nil => simp_all
  | cons a as ih =>
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem (perm.mem_iff.mp List.mem_cons_self)
    have rest : as.Perm (pre++post) := (perm.trans List.perm_middle).cons_inv
    have smaller := ih (pre++post) (List.pairwise_cons.mp sorted).2 rest
    refine le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_left smaller (sub_nonneg.mpr (hp a))) _) ?_
    apply pull; intro b hb
    exact (List.pairwise_cons.mp sorted).1 b (rest.mem_iff.mpr (List.mem_append_left _ hb))

end InformationTheory
