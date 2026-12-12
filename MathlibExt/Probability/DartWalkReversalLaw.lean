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
# Stationary flow for a nonbacktracking dart walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definitions 2.48 and 2.50, pp. 35–37. Vadhan defines ordinary finite walks and analyzes
regular transition matrices. The irregular dart kernel excluding the reverse edge and its
stationary uniform law are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DartWalkReversalLaw
open Finset
variable {D V : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]

/-- **Legal next darts.** A dart has a tail and the tail of its reverse is its head. From
a fixed dart take any dart at its head except the particular reverse just traversed. This
excludes an immediate return along the same edge, not on a different parallel edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definitions 2.48 and 2.50, pp. 35–37. The source samples an incident edge. This
restricted successor set keeps the preceding dart as part of the state. -/
def next (tail : D → V) (rev : Equiv.Perm D) (i : D) :=
  (univ.filter (fun j ↦ tail j=tail (rev i))).erase (rev i)

/-- **Transition table.** On legal successors give equal mass to each; every other entry
is zero. If a head has only one outgoing dart the row is all zeros, so the probability
claims explicitly exclude that case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definitions 2.48 and 2.50, pp. 35–37. Vadhan gives an unrestricted graph-walk matrix. The
denominators here count permissible continuations. -/
noncomputable def step (tail : D → V) (rev : Equiv.Perm D) (i j : D) : ℝ :=
  if j ∈ next tail rev i then ((next tail rev i).card : ℝ)⁻¹ else 0

/-- **Uniform stationary flow with reversal of darts.** For finite darts paired by an
involutive permutation, assume each head has at least two incident outgoing darts. Rows
and columns then have mass one. Reversing a transition and reversing both darts preserves
its weight even when the vertex degrees are unequal. Hence uniform mass on darts is
stationary, and its tail projection is proportional to outgoing degree, not generally
uniform over vertices. The last identity counts this projection before normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definitions 2.48 and 2.50, pp. 35–37. Vadhan discusses regular graph matrices. The
reversal symmetry and stationary law of this irregular nonbacktracking walk are derived here. -/
theorem flow (tail : D → V) (rev : Equiv.Perm D) (inv : Function.Involutive rev)
    (degree : ∀ i, 2 ≤ #{j | tail j=tail i}) :
    (∀ i j, step tail rev i j = step tail rev (rev j) (rev i)) ∧
      (∀ i, ∑ j,step tail rev i j=1) ∧ (∀ j, ∑ i,step tail rev i j=1) ∧
      ∀ v, (∑ i, if tail i=v then (1:ℝ) else 0) = #{i | tail i=v} := by
  classical
  have size i : (next tail rev i).card = (univ.filter (fun j ↦ tail j=tail (rev i))).card-1 := by
    unfold next; rw [card_erase_of_mem (by simp)]
  have sym i j : step tail rev i j=step tail rev (rev j) (rev i) := by
    have mem : j ∈ next tail rev i ↔ rev i ∈ next tail rev (rev j) := by
      simp only [next,mem_erase,mem_filter,mem_univ,true_and,inv j]; tauto
    unfold step; by_cases e : j ∈ next tail rev i
    · rw [ite_eq_left e,ite_eq_left (mem.mp e),size,size,
        inv j,(mem_filter.mp (mem_of_mem_erase e)).2]
    · rw [ite_eq_right e,ite_eq_right (fun h ↦ e (mem.mpr h))]
  have row i : (∑ j,step tail rev i j)=1 := by
    have pos : 0 < (next tail rev i).card := by rw [size]; have := degree (rev i); omega
    simp only [step,← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_of_subset (subset_univ _)]
    exact mul_inv_cancel₀ (by exact_mod_cast pos.ne')
  refine ⟨sym,row,?_,?_⟩
  · intro j; simp_rw [sym _ j]; rw [Equiv.sum_comp rev, row]
  · intro v; simp

end MathlibExt.Probability.DartWalkReversalLaw
