/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Restart cutoffs for zero-error randomized algorithms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, discussion of Las Vegas expected running time and Definition 2.15, pp. 20–21. Vadhan
distinguishes zero-error random running time from bounded-error algorithms. The cutoff cost ratio
and adaptive finite-horizon certificate are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AdaptiveRestartCostRatios
open Finset
variable {B : Type*} [Fintype B]

/-- **One cutoff attempt.** The attempt pays its stated mean nonnegative cost. It either
succeeds or fails with an observed finite failure label, whose unconditional masses sum to
one minus the success probability. A policy may react to the entire history of failed runs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, discussion of Las Vegas expected running time and Definition 2.15, pp. 20–21. Vadhan
defines expected running time for zero-error computation. This cutoff-attempt model is local. -/
structure Attempt (B : Type*) [Fintype B] where
  cost : ℝ
  success : ℝ
  fail : B → ℝ
  cost_nonneg : 0 ≤ cost
  success_nonneg : 0 ≤ success
  fail_nonneg : ∀ b, 0 ≤ fail b
  total : success + ∑ b, fail b = 1

/-- **Measure a finite restart policy.** Supply a real-valued stage reward on attempts (for
example mean cost or success probability), and add its expectation on all attempts reached
before the cap. The listed history prepends the latest failure. Fresh attempt laws ensure the
conditional values are those of the chosen cutoff even after exceptional previous failures.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, discussion of Las Vegas expected running time and Definition 2.15, pp. 20–21. The source
measures expected runtime. This finite policy evaluation with multiple possible failure labels is
defined here. -/
noncomputable def eval (π : List B → Attempt B) (f : Attempt B → ℝ) : ℕ → List B → ℝ
  | 0,_ => 0
  | n+1,h => f (π h) + ∑ b, (π h).fail b * eval π f n (b::h)

/-- **Exact cost-per-success gap under adaptive cutoffs.** If every selectable attempt has
mean cost at least $r$ times its success probability, the complete truncated policy obeys the
same inequality, for any history-dependent choices and any finite cap. Its gap is exactly
the expected sum of local gaps on reached attempts. Thus equality is not gained by averaging
positive and negative conditional errors when all local gaps are nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, discussion of Las Vegas expected running time and Definition 2.15, pp. 20–21. The book's
expected-time class does not impose or solve an optimal cutoff schedule. This adaptive accounting
theorem is local. -/
theorem budget (π : List B → Attempt B) (r : ℝ) (ok : ∀ h, r * (π h).success ≤ (π h).cost)
    (n : ℕ) (h : List B) :
    let debt := fun a : Attempt B ↦ a.cost-r*a.success
    eval π Attempt.cost n h-r*eval π Attempt.success n h = eval π debt n h ∧
       0 ≤ eval π debt n h := by
  intro debt; induction n generalizing h with
  | zero => simp [eval]
  | succ n ih =>
    constructor
    · have e (b : B) : (π h).fail b * eval π debt n (b::h) =
          (π h).fail b * eval π Attempt.cost n (b::h) -
          r*((π h).fail b * eval π Attempt.success n (b::h)) := by
        rw [← (ih (b::h)).1]; ring
      change _ - r*_ = debt (π h) + ∑ b, (π h).fail b * eval π debt n (b::h)
      simp_rw [e]; rw [sum_sub_distrib,← mul_sum]; dsimp only [debt,eval]; ring
    · exact add_nonneg (sub_nonneg.mpr (ok h))
        (sum_nonneg fun b _ ↦ mul_nonneg ((π h).fail_nonneg b) (ih _).2)

/-- **Constant cutoff attains the ratio.** Repeat one attempt with positive success chance
using fresh coins, at most $n$ times. Its total success chance is one minus the all-failure
power. Expected cost up to this cap equals cost per success times that chance, including
zero attempts. Hence a cutoff with least individual ratio attains the adaptive lower bound
without claiming a worst-case bound on an uncapped run.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, discussion of Las Vegas expected running time and Definition 2.15, pp. 20–21. The source
explains independent repetitions and zero-error expected time. This exact truncated cost profile
is derived here. -/
theorem constant (a : Attempt B) (pos : 0 < a.success) (n : ℕ) (h : List B) :
    eval (fun _ ↦ a) Attempt.success n h = 1-(1-a.success)^n ∧
    eval (fun _ ↦ a) Attempt.cost n h = (a.cost/a.success)*(1-(1-a.success)^n) := by
  have e : ∑ b,a.fail b = 1-a.success := by linarith [a.total]
  induction n generalizing h with
  | zero => simp [eval]
  | succ n ih =>
    simp only [eval]; simp_rw [(ih _).1,(ih _).2,← sum_mul,e,pow_succ]
    constructor
    · ring
    · field_simp; ring

/-- **One cutoff on a runtime table.** With finite nonnegative unit-mass seed weights, stop
at the lesser of runtime and cutoff. A run finishing by the cutoff succeeds; a failure can
report its seed so that the following cutoff may depend on the observed failure.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, discussion of Las Vegas expected running time and Definition 2.15, pp. 20–21. Vadhan
defines expected running time without choosing a restart rule. This truncated attempt and its
label law are local. -/
noncomputable def attempt (times : B → ℕ) (p : B → ℝ) (hp : ∀ b, 0 ≤ p b)
    (sumP : ∑ b, p b = 1) (t : ℕ) : Attempt B where
  cost := ∑ b, p b*(min (times b) t : ℕ)
  success := ∑ b, if times b ≤ t then p b else 0
  fail b := if times b ≤ t then 0 else p b
  cost_nonneg := sum_nonneg fun b _ ↦ mul_nonneg (hp b) (Nat.cast_nonneg _)
  success_nonneg := sum_nonneg fun b _ ↦ by split_ifs <;> simp [hp]
  fail_nonneg b := by split_ifs <;> simp [hp]
  total := by rw [← sum_add_distrib,← sumP]; apply sum_congr rfl; intro b _; split_ifs <;> simp

/-- **Optimize over a finite menu of runtime cutoffs.** Take integer runtimes on a finite
seed set with nonnegative weights summing to one, and a nonempty finite menu $S$ of cutoffs.
An attempt at cutoff $t$ succeeds when the runtime is at most $t$ and is charged the lesser of
runtime and $t$; assume each cutoff in $S$ has positive success probability. Then some
$t \in S$, with ratio $r$ of mean cost to success probability, satisfies the following for
every policy that picks cutoffs from $S$ as a function of the history of failed seeds, every
cap $n$ on the number of attempts and every initial history: $r$ times the policy's success
probability up to the cap is at most its expected cost up to the cap. When that success
probability is positive, the policy's cost per success is therefore at least $r$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, discussion of Las Vegas expected running time and Definition 2.15, pp. 20–21. The source
defines zero-error expected running time. The explicit menu, truncation costs and optimal-ratio
guarantee are derived here. -/
theorem menu (times : B → ℕ) (p : B → ℝ) (hp : ∀ b, 0 ≤ p b) (sumP : ∑ b, p b = 1)
    (S : Finset ℕ) (ne : S.Nonempty) (positive : ∀ t ∈ S, 0 < ∑ b, if times b ≤ t then p b else 0) :
    let A := attempt times p hp sumP
    ∃ t ∈ S, ∀ (choose : List B → ℕ), (∀ h, choose h ∈ S) → ∀ n h,
      ((A t).cost/(A t).success)*eval (A ∘ choose) Attempt.success n h ≤
        eval (A ∘ choose) Attempt.cost n h := by
  intro A; obtain ⟨t,ts,least⟩ := S.exists_min_image (fun t ↦ (A t).cost/(A t).success) ne
  refine ⟨t,ts,?_⟩; intro choose hc n h
  have ok l : (A t).cost/(A t).success*((A ∘ choose) l).success ≤ ((A ∘ choose) l).cost :=
    (le_div_iff₀ (positive (choose l) (hc l))).mp (least _ (hc l))
  obtain ⟨eq,nn⟩ := budget (A ∘ choose) _ ok n h; linarith

end MathlibExt.Probability.AdaptiveRestartCostRatios
