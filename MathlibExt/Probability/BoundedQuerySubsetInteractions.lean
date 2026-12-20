/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Interaction order of unbiased subset lookups

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Vadhan bounds deterministic
queries for worst-case accuracy of an oracle average. The exact unbiased representation with
signed outputs is a different finite query model derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.BoundedQuerySubsetInteractions
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Pure interaction on a subset.** View a Boolean population as its finite set of ones.
Subtract all lower-order terms already determined on strict subsets from the value at the
given population. The term at the empty set is the baseline output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Vadhan studies oracle queries
to bounded functions. This subset expansion for real Boolean-population functionals is local. -/
noncomputable def interaction (F : Finset I → ℝ) (S : Finset I) : ℝ :=
  F S - ∑ T : S.ssubsets, interaction F T.val
termination_by S.card
decreasing_by exact card_lt_card (mem_ssubsets.mp T.property)

private theorem subSum (c : Finset I → ℝ) (S : Finset I) :
    (∑ T : S.ssubsets,c T.val)+c S = ∑ T ∈ S.powerset,c T := by
  rw [Finset.sum_coe_sort]; exact sum_erase_add S.powerset c (mem_powerset_self S)

/-- **Unique subset expansion.** For each real target, its value on a finite set of ones
is the sum of its pure interactions over the subsets. These coefficients are unique without
any positivity assumption. A genuine higher-order interaction cannot be cancelled by
changing coefficients on smaller inspected sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. The book bounds queries for
worst-case accuracy. The algebraic uniqueness statement for exact mean representations is derived
here. -/
theorem expand (F : Finset I → ℝ) :
    (∀ S, (∑ T ∈ S.powerset,interaction F T)=F S) ∧
      ∀ c : Finset I → ℝ, (∀ S, (∑ T ∈ S.powerset,c T)=F S) → c=interaction F := by
  constructor
  · intro S; have e := subSum (interaction F) S
    have defn := interaction.eq_1 F S; linarith
  · intro c fit; funext S; induction S using Finset.strongInductionOn with
    | _ S ih =>
      have h : (∑ T : S.ssubsets,c T.val) = ∑ T : S.ssubsets,interaction F T.val :=
        sum_congr rfl fun T _ ↦ ih T.val (mem_ssubsets.mp T.property)
      have e := subSum c S; rw [fit,h] at e; rw [interaction.eq_1]; linarith

/-- **Exact nonadaptive query budget.** On a finite Boolean population, a target is a sum
of table lookups, each inspecting at most $k$ positions chosen without seeing the input,
iff every interaction on more than $k$ positions vanishes. A finite random choice is
represented by absorbing its probability into each table; conversely, if the sum has no
terms, return zero without querying, and otherwise choose a term uniformly and scale its
signed output by the number of terms. This is an unbiasedness result only,
with no bound on the variance or pointwise error of the returned value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Proposition 2.25 gives a
deterministic lower bound for bounded oracle averages. This exact criterion uses unrestricted
signed lookup outputs and nonadaptive subsets. -/
theorem budget [Finite I] (F : Finset I → ℝ) (k : ℕ) :
    (∃ Q : Finset (Finset I), ∃ L : Finset I → Finset I → ℝ, (∀ a ∈ Q, a.card ≤ k) ∧
      ∀ S, F S = ∑ a ∈ Q,L a (S ∩ a)) ↔ ∀ T, k < T.card → interaction F T=0 := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · rintro ⟨Q,L,cap,fit⟩
    let c := fun T ↦ ∑ a ∈ Q, if T ⊆ a then interaction (L a) T else 0
    have e : c=interaction F := (expand F).2 c (by
      intro S; rw [fit]; dsimp only [c]; rw [sum_comm]; apply sum_congr rfl; intro a _
      rw [← (expand (L a)).1 (S ∩ a),← sum_filter]; congr 1; ext T; simp)
    intro T hi; rw [← e]; apply sum_eq_zero; intro a ha
    exact ite_eq_right (fun sub ↦ (not_le_of_gt hi) ((card_le_card sub).trans (cap a ha)))
  · intro hi
    let Q := univ.filter fun a : Finset I ↦ a.card ≤ k
    refine ⟨Q,fun a s ↦ if s=a then interaction F a else 0,fun a ha ↦ (mem_filter.mp ha).2,?_⟩
    intro S; rw [← (expand F).1 S,← sum_filter]
    have eq : Q.filter (fun a ↦ S ∩ a=a) = S.powerset.filter (fun a ↦ a.card ≤ k) := by
      ext a; simp [Q]; tauto
    rw [eq]; symm; apply sum_subset (filter_subset ..); intro a ha hn
    exact hi a (lt_of_not_ge fun h ↦ hn (mem_filter.mpr ⟨ha,h⟩))

end MathlibExt.Probability.BoundedQuerySubsetInteractions
