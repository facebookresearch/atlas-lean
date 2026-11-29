/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Consumer.ExpenditureFunction
public import Mathlib.Topology.Algebra.Ring.Real
import Domains.Economics.Consumer.BudgetSetCompact
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Monotonicity of the expenditure function

For finitely many goods, let `u` be continuous on the nonnegative orthant `X`. At strictly
positive prices and every target in `u '' X`, the minimum cost of reaching at least the target
is attained. Expenditure on these targets is nondecreasing in coordinatewise prices on the
strictly positive orthant. At fixed strictly positive prices it is nondecreasing on `u '' X`,
strictly increasing on the attained levels at or above `u 0`, and zero at attained levels at or
below `u 0`.

The notes assume a continuous utility representing weakly monotone, locally nonsatiated and
strictly convex preferences, allow nonnegative prices, and specify an exact utility target.
Here utility need only be continuous on the orthant, the constraint is to reach at least the
target, and all prices must be strictly positive. With a zero price, expenditure need not be
strictly increasing. Strict growth here is on attained levels at or above `u 0`.

## References

* Susan Athey, *Handout on Consumer Theory*, MIT 14.121, Fall 1998, §I, p. 1
  (expenditure minimization), and §V, Proposition 2(ii), p. 4 (monotonicity).
-/

public section

namespace MathlibExt.Economics.ExpenditureFunction

open Set
open MathlibExt.Economics.Consumer (isCompact_nonnegBudgetSet mem_nonnegBudgetSet nonnegBudgetSet)

private theorem exists_minimizer {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ℝ}
    (hu : ContinuousOn u (Ici 0)) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    {v : ℝ} (hv : v ∈ u '' Ici 0) :
    ∃ x ∈ Ici 0, v ≤ u x ∧ expenditure u (Ici 0) p v = p ⬝ᵥ x ∧
      ∀ y ∈ Ici 0, v ≤ u y → expenditure u (Ici 0) p v ≤ p ⬝ᵥ y := by
  obtain ⟨z, hz, rfl⟩ := hv
  let B := nonnegBudgetSet p (p ⬝ᵥ z)
  let S := B ∩ u ⁻¹' Ici (u z)
  have hB : IsCompact B := isCompact_nonnegBudgetSet hp
  have hBX : B ⊆ Ici 0 := fun _ hy => (mem_nonnegBudgetSet.mp hy).1
  have hS : IsCompact S := hB.of_isClosed_subset
    ((hu.mono hBX).preimage_isClosed_of_isClosed hB.isClosed isClosed_Ici) inter_subset_left
  have hzS : z ∈ S := ⟨mem_nonnegBudgetSet.mpr ⟨hz, le_rfl⟩, le_rfl⟩
  have hcost : Continuous (fun x => p ⬝ᵥ x) := continuous_const.dotProduct continuous_id
  obtain ⟨x, hxS, hxMin⟩ := hS.exists_isMinOn ⟨z, hzS⟩ hcost.continuousOn
  have hxBudget := mem_nonnegBudgetSet.mp hxS.1
  have hx : x ∈ Ici 0 := hxBudget.1
  -- A bundle outside the cost cap cannot improve the minimum inside it.
  have hmin (y : ι → ℝ) (hy : y ∈ Ici 0) (hyu : u z ≤ u y) : p ⬝ᵥ x ≤ p ⬝ᵥ y := by
    by_cases hyCost : p ⬝ᵥ y ≤ p ⬝ᵥ z
    · exact isMinOn_iff.mp hxMin y ⟨mem_nonnegBudgetSet.mpr ⟨hy, hyCost⟩, hyu⟩
    · exact hxBudget.2.trans (lt_of_not_ge hyCost).le
  have he : expenditure u (Ici 0) p (u z) = p ⬝ᵥ x := expenditure_eq_of_minimizer hx hxS.2 hmin
  exact ⟨x, hx, hxS.2, he, fun y hy hyu => he.trans_le (hmin y hy hyu)⟩

/-- **Monotonicity of the expenditure function.** For finitely many goods, suppose `u` is
continuous on the nonnegative orthant `X`. Let `e p v` be the real infimum of the costs `p ⬝ᵥ x`
of bundles `x ∈ X` with `v ≤ u x`. For every strictly positive price vector `p` and attained
utility `v ∈ u '' X`, there is a feasible bundle of least cost whose cost equals `e p v`. At each
attained level, `e` is nondecreasing in coordinatewise prices on the strictly positive orthant.
At each strictly positive price vector, `e` is nondecreasing on the attained levels, strictly
increasing on attained levels at or above `u 0`, and zero on attained levels at or below `u 0`.

Source: Susan Athey, *Handout on Consumer Theory*, MIT 14.121, Fall 1998, §V, Proposition 2(ii),
p. 4. Unlike the notes, this result is stated at strictly positive prices, uses an at-least
utility constraint, and needs only continuity on the orthant, not the weak monotonicity, local
nonsatiation or strict convexity of preferences assumed there.
-/
theorem expenditure_monotonicity {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ℝ}
    (hu : ContinuousOn u (Ici 0)) :
    let X : Set (ι → ℝ) := Ici 0
    let P : Set (ι → ℝ) := {p | ∀ i, 0 < p i}
    let e := expenditure u X
    (∀ p ∈ P, ∀ v ∈ u '' X, ∃ x ∈ X, v ≤ u x ∧
      (∀ y ∈ X, v ≤ u y → p ⬝ᵥ x ≤ p ⬝ᵥ y) ∧ e p v = p ⬝ᵥ x) ∧
    (∀ v ∈ u '' X, MonotoneOn (fun p => e p v) P) ∧
    (∀ p ∈ P, MonotoneOn (e p) (u '' X)) ∧
    (∀ p ∈ P, StrictMonoOn (e p) ((u '' X) ∩ Ici (u 0))) ∧
    (∀ p ∈ P, ∀ v ∈ u '' X, v ≤ u 0 → e p v = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    obtain ⟨x, hx, hxu, he, hmin⟩ := exists_minimizer hu hp hv
    exact ⟨x, hx, hxu, fun y hy hyu => he.symm.trans_le (hmin y hy hyu), he⟩
  · intro v hv p hp q hq hpq
    obtain ⟨x, hx, hxu, hqv, _⟩ := exists_minimizer hu hq hv
    obtain ⟨_, _, _, _, hpmin⟩ := exists_minimizer hu hp hv
    calc
      expenditure u (Ici 0) p v ≤ p ⬝ᵥ x := hpmin x hx hxu
      _ ≤ q ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hpq hx
      _ = expenditure u (Ici 0) q v := hqv.symm
  · intro p hp v hv w hw hvw
    obtain ⟨x, hx, hxu, he, _⟩ := exists_minimizer hu hp hw
    obtain ⟨_, _, _, _, hmin⟩ := exists_minimizer hu hp hv
    exact (hmin x hx (hvw.trans hxu)).trans_eq he.symm
  · intro p hp v hv w hw hvw
    obtain ⟨x, hx, hxu, he, _⟩ := exists_minimizer hu hp hw.1
    obtain ⟨_, _, _, _, hmin⟩ := exists_minimizer hu hp hv.1
    have hv0 : u 0 ≤ v := hv.2
    have hxne : x ≠ 0 := by
      intro h
      rw [h] at hxu
      exact (hvw.trans_le hxu).not_ge hv0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxne
    have hpos : 0 < p ⬝ᵥ x := Finset.sum_pos'
      (fun j _ => mul_nonneg (hp j).le (hx j))
      ⟨i, Finset.mem_univ i, mul_pos (hp i) (lt_of_le_of_ne (hx i) (Ne.symm hi))⟩
    have hscale (t : ℝ) (ht : 0 ≤ t) : t • x ∈ Ici 0 :=
      fun j => mul_nonneg ht (hx j)
    have hrad : ContinuousOn (fun t : ℝ => u (t • x)) (Icc 0 1) :=
      hu.comp (continuous_id.smul continuous_const).continuousOn (fun t ht => hscale t ht.1)
    -- A utility strictly between the two targets is reached before the endpoint.
    have hmid : (v + w) / 2 ∈ Icc (u ((0 : ℝ) • x)) (u ((1 : ℝ) • x)) := by
      rw [zero_smul, one_smul]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, htu⟩ := intermediate_value_Icc zero_le_one hrad hmid
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
      rintro rfl
      simp only [one_smul] at htu
      linarith)
    calc
      expenditure u (Ici 0) p v ≤ p ⬝ᵥ (t • x) := hmin _ (hscale t ht.1) (by linarith)
      _ = t * (p ⬝ᵥ x) := dotProduct_smul t p x
      _ < expenditure u (Ici 0) p w := by
        rw [he]
        simpa only [one_mul] using mul_lt_mul_of_pos_right ht1 hpos
  · intro p hp v hv hv0
    obtain ⟨x, hx, _, he, hmin⟩ := exists_minimizer hu hp hv
    refine le_antisymm ?_ ?_
    · simpa only [dotProduct_zero] using hmin 0 (mem_Ici.mpr le_rfl) hv0
    · rw [he]
      exact dotProduct_nonneg_of_nonneg (fun i => (hp i).le) hx

end MathlibExt.Economics.ExpenditureFunction
