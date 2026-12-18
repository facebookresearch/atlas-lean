/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Uniform robustness of greedy conditional sign choices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, bitwise conditional expectations, pp. 59–60; §2.3.4, cut scores, pp. 31–32. Vadhan fixes
choices using conditional expectations. The sharp all-orders error test for quadratic sign
objectives is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OrderRobustQuadraticBitFixing
open Finset

/-- **Target-signed conditional field for an unassigned bit.** With independent fair
unassigned signs, linear coefficients and symmetric pair coefficients, half the conditional
score advantage of the target sign at $i$ is its signed linear weight plus the pair terms
to previously fixed sites. The prefix records a set of sites already fixed at target.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, bitwise conditional expectations, pp. 59–60; §2.3.4, cut scores, pp. 31–32. Vadhan fixes
coin bits using conditional expectations. The target-aligned field for a quadratic score is
defined here. -/
def field {I : Type*} (a t : I → ℝ) (B : I → I → ℝ) (S : Finset I) (i : I) :=
  t i*a i+∑ j ∈ S,t i*B i j*t j

/-- **One adverse prefix per site gives the sharp comparison-error threshold for every order.**
On finitely many sites, at any correct prefix the signed comparison may move by at most the
nonnegative error budget for the next site. Ties can be resolved against the target. Correctness
at every prefix in every order is equivalent to a strict test at each site: include exactly the
other sites with negative signed pair contribution. For that prefix the lower error endpoint
attains the reported worst field. The statement on fields permits arbitrary real coefficients
and targets; signs and symmetric pair weights give the quadratic bit-fixing interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, bitwise conditional expectations, pp. 59–60; §2.3.4, cut scores, pp. 31–32. Vadhan
describes conditional bitwise choices. The worst-prefix test and witness for noisy quadratic
comparisons are proved here. -/
theorem certificate {I : Type*} [Fintype I] [DecidableEq I] (a t e : I → ℝ) (B : I → I → ℝ)
    (nonneg : ∀ i, 0 ≤ e i) :
    let adverse := fun i ↦ (univ.erase i).filter (fun j ↦ t i*B i j*t j < 0)
    let worst := fun i ↦ field a t B (adverse i) i-e i
    (∀ i,IsLeast {v : ℝ | ∃ S : Finset I,i∉S ∧ ∃ δ : ℝ,|δ| ≤ e i ∧
      v=field a t B S i+δ} (worst i)) ∧
      ((∀ (S : Finset I) i,i∉S → ∀ δ : ℝ,|δ| ≤ e i → 0 < field a t B S i+δ) ↔
        ∀ i,0 < worst i) := by
  classical
  intro adverse worst
  have skip i : i∉adverse i := fun h ↦ (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have low i (S : Finset I) (out : i∉S) : field a t B (adverse i) i ≤ field a t B S i := by
    let w := fun j ↦ t i*B i j*t j
    have le : ∑ j ∈ adverse i,w j ≤ ∑ j ∈ S∩adverse i,w j := by
      apply sum_le_sum_of_subset_of_nonpos inter_subset_right
      intro j hj _; exact (mem_filter.mp hj).2.le
    have hi : ∑ j ∈ S∩adverse i,w j ≤ ∑ j ∈ S,w j := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_left
      intro j hj outside; by_contra! neg
      have ji : j≠i := fun z ↦ out (z ▸ hj)
      exact outside (mem_inter.mpr ⟨hj,mem_filter.mpr ⟨mem_erase.mpr ⟨ji,mem_univ _⟩,neg⟩⟩)
    exact add_le_add (le_refl _) (le.trans hi)
  have endpt i : abs (-e i) ≤ e i := by rw [abs_neg,abs_of_nonneg (nonneg i)]
  have least i : IsLeast {v : ℝ | ∃ S : Finset I,i∉S ∧ ∃ δ : ℝ,|δ| ≤ e i ∧
      v=field a t B S i+δ} (worst i) := by
    refine ⟨⟨adverse i,skip i,-e i,endpt i,by dsimp only [worst]; ring⟩,?_⟩
    rintro v ⟨S,out,δ,hδ,rfl⟩; exact add_le_add (low i S out) (abs_le.mp hδ).1
  exact ⟨least,⟨fun h i ↦ h (adverse i) i (skip i) (-e i) (endpt i),
    fun h S i out δ hδ ↦ (h i).trans_le ((least i).2 ⟨S,out,δ,hδ,rfl⟩)⟩⟩

end MathlibExt.Combinatorics.OrderRobustQuadraticBitFixing
