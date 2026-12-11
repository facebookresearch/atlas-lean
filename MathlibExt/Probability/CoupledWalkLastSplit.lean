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
# Last-split accounting for coupled walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, pp. 35–36. Vadhan evolves finite walk laws by their
transition matrices. This coupled experiment allows equal walkers to split again after meeting; it
is not an absorbing coupling.
-/

@[expose] public section
namespace MathlibExt.Probability.CoupledWalkLastSplit
open Finset
variable {I : Type*} [Fintype I]

/-- **Move a finite mass profile forward.** A row indexed by the current state gives
the weights of its possible successors. In a coupled walk a state is a pair of positions;
the subset used below consists of the unequal pairs. Normalization is only needed for a
probability interpretation, not for the finite transport formulas.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, pp. 35–36. Vadhan describes updating a walk by its
transition table. The disagreement excursion here uses a marked subset of the joint state space.
-/
noncomputable def push (P : I → I → ℝ) (u : I → ℝ) (j : I) := ∑ i,u i*P i j

/-- **Mass surviving consecutive steps inside a marked set.** Discard a transition
if its destination leaves the set, and iterate for the given number of steps on an initially
supported profile. In the application the marked set is disagreement, so this counts only
trajectories that have not met again since their most recent split.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, pp. 35–36. The source studies walk hitting. Killing at
agreement here distinguishes the current disagreement excursion from all earlier ones. -/
noncomputable def survive (P : I → I → ℝ) (S : Finset I) [DecidableEq I] : ℕ → (I → ℝ) → I → ℝ
  | 0,u => u
  | n+1,u => fun j ↦ if j ∈ S then push P (survive P S n u) j else 0

/-- **Resolve terminal disagreement by the last entrance.** For a finite joint walk,
restrict its law to the disagreement set at each time. The final restriction splits into
initial disagreement surviving throughout and later entrances surviving since their entry.
Entrances are computed from the unrestricted law on agreeing states, so the walkers may
split after a reunion. If the next disagreeing mass from existing disagreement is at most
$q$ times its current mass, and new entrances have mass at most $e$ each step, obtain the
geometric finite-time bound. Nonnegative $q$ suffices algebraically; $q<1$ makes it contract.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, pp. 35–36. Vadhan evolves a finite walk on a graph. The
killed excursions, reinjection term and repeated-split bound here are derived for a supplied
joint walk. -/
theorem resolve [DecidableEq I] (P : I → I → ℝ) (S : Finset I) (u : ℕ → I → ℝ)
    (evolve : ∀ n j, u (n + 1) j = push P (u n) j) :
    let off := fun n j ↦ if j ∈ S then u n j else 0
    let enter := fun n j ↦ if j ∈ S then ∑ i ∈ univ \ S,u n i*P i j else 0
    let mass := fun f : I → ℝ ↦ ∑ i,f i
    (∀ n j, off n j=survive P S n (off 0) j+
      ∑ t ∈ range n,survive P S (n-(t+1)) (enter t) j) ∧
      (∀ q e : ℝ,0 ≤ q → (∀ n,mass (survive P S 1 (off n)) ≤ q*mass (off n)) →
        (∀ n,mass (enter n) ≤ e) → ∀ n,mass (off n) ≤ q^n*mass (off 0)+e*∑ t ∈ range n,q^t) := by
  classical
  intro off enter mass
  have one n j : off (n+1) j=survive P S 1 (off n) j+enter n j := by
    by_cases h : j ∈ S
    · simp only [off,enter,survive,h,ite_true,evolve,push]; simp_rw [ite_mul,zero_mul,sum_ite_mem]
      rw [univ_inter,add_comm,sum_sdiff (subset_univ S)]
    · simp [off,enter,survive,h]
  constructor
  · intro n; induction n with
    | zero => simp [survive]
    | succ n ih =>
      intro j; rw [one,sum_range_succ]; simp only [Nat.sub_self,survive]
      have step t (ht : t ∈ range n) : n+1-(t+1)=(n-(t+1))+1 := by have := mem_range.mp ht; omega
      rw [sum_congr rfl fun t ht ↦ congrArg (fun k ↦ survive P S k (enter t) j) (step t ht)]
      by_cases h : j ∈ S
      · simp only [h,ite_true,survive,push]; simp_rw [ih,add_mul,sum_mul,sum_add_distrib]
        rw [sum_comm (s := (univ : Finset I)) (t := range n)]; ring
      · simp [h,survive]
  · intro q e hq stay fresh n; induction n with
    | zero => simp
    | succ n ih =>
      have update : mass (off (n+1))=mass (survive P S 1 (off n))+mass (enter n) := by
        dsimp [mass]; simp_rw [one,sum_add_distrib]
      have geom : q*(∑ t ∈ range n,q^t)+1=∑ t ∈ range (n+1),q^t := by
        rw [sum_range_succ',pow_zero,mul_sum]; congr 1; apply sum_congr rfl; intro t _; ring
      rw [update]; apply (add_le_add (stay n) (fresh n)).trans
      apply (add_le_add (mul_le_mul_of_nonneg_left ih hq) (le_refl e)).trans_eq
      rw [← geom,pow_succ]; ring

end MathlibExt.Probability.CoupledWalkLastSplit
