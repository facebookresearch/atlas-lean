/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Minimax inspection of an interval-bounded oracle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Vadhan proves a query
obstruction for additive oracle averaging. The sharp heterogeneous-interval minimax radius and
matching nonadaptive estimator are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.IntervalOracleMinimaxRadius
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Uninspected width.** Coordinates may vary independently throughout their respective
intervals $[0,w_i]$. Removing the inspected coordinates leaves this much possible spread
in the sum. For nonzero lower endpoints subtract their known contributions first.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Vadhan asks about an unknown
bounded oracle average. These coordinates allow different widths, and the target is their
unnormalized sum. -/
noncomputable def width (w : I → ℝ) (S : Finset I) := ∑ i ∈ Sᶜ,w i

/-- **Certificate model for an adaptive oracle estimate.** For each possible input, a
set of at most $k$ inspected coordinates suffices to determine the returned estimate on
all inputs agreeing there. In particular an actual deterministic $k$-query decision tree
has this property by using its path on that input. No condition is imposed on inspection
order or running time, so lower bounds hold even for this larger certificate model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. The source compares oracle
algorithms on indistinguishable inputs. The certificate formulation makes the comparison
independent of a particular tree encoding. -/
def certified (k : ℕ) (alg : (I → ℝ) → ℝ) := ∀ x, ∃ S : Finset I,S.card ≤ k ∧
  ∀ y, (∀ i ∈ S,y i=x i) → alg y=alg x

/-- **Sharp deterministic inspection radius.** For nonnegative widths over finitely
many coordinates, fix a budget and a legal query set minimizing the remaining total width.
Every certified adaptive estimator suffers error at least half this remaining width on
some legal input. Conversely inspecting this one fixed set and filling unobserved coordinates
at their midpoints has error at most that radius on all inputs. An optimal set exists by
finiteness and is obtained by querying largest widths. Randomized average error and prior
information linking different coordinates are not part of this claim.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Proposition 2.25 uses an
oracle-query lower bound. The exact interval-weighted minimax radius, matching midpoint rule and
certificate proof are derived here. -/
theorem radius (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ℕ) (best : Finset I) (budget : best.card ≤ k)
    (opt : ∀ S : Finset I,S.card ≤ k → width w best ≤ width w S) :
    (∀ alg,certified k alg → ∃ x : I → ℝ,(∀ i,0 ≤ x i ∧ x i ≤ w i) ∧
        width w best/2 ≤ |alg x-∑ i,x i|) ∧
      ∃ alg,certified k alg ∧ ∀ x : I → ℝ,(∀ i,0 ≤ x i ∧ x i ≤ w i) →
        |alg x-∑ i,x i| ≤ width w best/2 := by
  classical
  constructor
  · intro alg cert; let mid := fun i ↦ w i/2
    obtain ⟨S,cap,det⟩ := cert mid
    let lo := fun i ↦ if i ∈ S then mid i else 0
    let hi := fun i ↦ if i ∈ S then mid i else w i
    have a := det lo (fun i h ↦ ite_eq_left h); have b := det hi (fun i h ↦ ite_eq_left h)
    have gap : (∑ i,hi i)-(∑ i,lo i)=width w S := by
      rw [← sum_sub_distrib]; unfold width
      rw [← sum_filter_add_sum_filter_not univ (fun i ↦ i ∈ S)]
      have zero : (∑ i with i ∈ S, (hi i-lo i))=0 := sum_eq_zero (fun i h ↦ by
        simp [hi,lo,(mem_filter.mp h).2])
      rw [zero,zero_add]; apply sum_congr (by ext; simp) ; intro i h
      simp [hi,lo,mem_compl.mp h]
    have loLegal i : 0 ≤ lo i ∧ lo i ≤ w i := by
      dsimp [lo,mid]; split_ifs <;> constructor <;> linarith [hw i]
    have hiLegal i : 0 ≤ hi i ∧ hi i ≤ w i := by
      dsimp [hi,mid]; split_ifs <;> constructor <;> linarith [hw i]
    by_cases h : width w best/2 ≤ |alg lo-∑ i,lo i|
    · exact ⟨lo,loLegal,h⟩
    · refine ⟨hi,hiLegal,?_⟩
      have t := le_abs_self (alg lo-∑ i,lo i); have t' := neg_le_abs (alg hi-∑ i,hi i)
      rw [a] at t; rw [b] at t'; rw [a] at h; rw [b]; linarith [opt S cap]
  · let alg := fun x : I → ℝ ↦ (∑ i ∈ best,x i)+width w best/2
    refine ⟨alg,fun x ↦ ⟨best,budget,fun y h ↦ ?_⟩,?_⟩
    · dsimp [alg]; rw [sum_congr rfl h]
    · intro x hx; dsimp [alg]; rw [← sum_add_sum_compl best]
      have bounds : 0 ≤ ∑ i ∈ bestᶜ,x i := sum_nonneg (fun i _ ↦ (hx i).1)
      have upper : (∑ i ∈ bestᶜ,x i) ≤ width w best := sum_le_sum (fun i _ ↦ (hx i).2)
      rw [abs_le]; constructor <;> linarith

end MathlibExt.Probability.IntervalOracleMinimaxRadius
