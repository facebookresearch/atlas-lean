/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.CoordinatedWrightFisher.Generators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polynomial checks of the Bernstein generator identity -/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.CoordinatedWrightFisher

/-- At the type-A boundary, the Bernstein sum reads the first coefficient.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, (2.10) and Proposition 2.3](https://arxiv.org/abs/2407.01242v2).

All terms except the first vanish by a positive power of zero. -/
theorem evaluate_zero (v : Coeff) : evaluate 0 v = entry v 0 := by
  unfold evaluate
  rw [Finset.sum_eq_single 0]
  · simp [basis]
  · intro i hi hn
    simp [basis, zero_pow hn]
  · simp

/-- At the type-a boundary, the Bernstein sum reads the last coefficient.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, (2.10) and Proposition 2.3](https://arxiv.org/abs/2407.01242v2).

Every earlier term has a positive power of `1-x`. -/
theorem evaluate_one (v : Coeff) : evaluate 1 v = entry v v.1 := by
  unfold evaluate
  rw [Finset.sum_eq_single v.1]
  · simp [basis]
  · intro i hi hn
    have hi' := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn
    simp [basis, zero_pow (Nat.sub_ne_zero_of_lt hi')]
  · simp

/-- Bernstein interpolation of two coefficients is the usual linear interpolation.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, equation (2.10)](https://arxiv.org/abs/2407.01242v2).

This is the two-term case of the defining sum. -/
theorem evaluate_linear (x u w : ℝ) : evaluate x (linear u w) = (1 - x) * u + x * w := by
  have h0 : entry (linear u w) 0 = u := rfl
  have h1 : entry (linear u w) 1 = w := rfl
  change ∑ i ∈ Finset.range 2, entry (linear u w) i * basis 1 i x = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
  norm_num [basis]
  ring

/-- A neutral jump has zero action on the linear frequency test for every mark.
This cancellation must occur before dividing by the squared mark.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §4.2, neutral generator](https://arxiv.org/abs/2407.01242v2).

The two parental contributions have opposite first-order terms. -/
theorem neutralChange_linear (x z u w : ℝ) :
    neutralChange (fun y => evaluate y (linear u w)) x z = 0 := by
  simp only [neutralChange, evaluate_linear]
  ring

/-- The quadratic neutral jump change is exactly `z² x(1-x)`, so its quotient is
regular for positive marks. It is not the quotient of two separated integrals.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §4.2, neutral generator](https://arxiv.org/abs/2407.01242v2).

The quadratic expression is derived by direct expansion. -/
theorem neutralChange_square (x z : ℝ) :
    neutralChange (fun y => y ^ 2) x z = z ^ 2 * x * (1 - x) := by
  unfold neutralChange
  ring

/-- A nonzero neutral mark has the same quadratic rate density independently of its
size. The atom at zero is handled by the Brownian term, not this division.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §4.2, neutral generator](https://arxiv.org/abs/2407.01242v2).

The result follows by dividing the quadratic neutral change. -/
theorem neutralQuotient_square (x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    neutralChange (fun y => y ^ 2) x z / z ^ 2 = x * (1 - x) := by
  rw [neutralChange_square]
  field_simp [hz]

/-- Full merger duality for every Bernstein polynomial. At a neutral mark of one a
population has the type of its one parent; the coefficient map keeps only the extremes.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2(a) and §4.2, neutral generator](https://arxiv.org/abs/2407.01242v2).

The two reduced coefficients are computed at indices zero and one. -/
theorem full_merger_duality (v : Coeff) (x : ℝ) :
    neutralChange (fun y => evaluate y v) x 1 = evaluate x (coalesce v.1 v) - evaluate x v := by
  have h0 : entry (coalesce v.1 v) 0 = entry v 0 := by
    simp [entry, coalesce]
  have h1 : entry (coalesce v.1 v) 1 = entry v v.1 := by
    simp [entry, coalesce, Nat.add_comm 1 v.1]
  have hd : (coalesce v.1 v).1 = 1 := by simp [coalesce]
  simp only [neutralChange, one_mul, sub_self, zero_mul]
  rw [show x + (1 - x) = 1 by ring, evaluate_one, evaluate_zero]
  unfold evaluate
  simp only [hd, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
  norm_num [basis]
  ring

/-- Forcing the only line picks the first or last coefficient, and agrees with full
individual replacement by the indicated type.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2(d,e)](https://arxiv.org/abs/2407.01242v2).

This checks the direction of the two coefficient index shifts. -/
theorem linear_force_duality (b : Bool) (x u w : ℝ) :
    evaluate x (mutate b 1 (linear u w)) = if b then w else u := by
  have hd : (mutate b 1 (linear u w)).1 = 0 := rfl
  have hc : entry (mutate b 1 (linear u w)) 0 = if b then w else u := by
    cases b <;> rfl
  simp [evaluate, hd, basis, hc]

private theorem pair_entry (b : Bool) (u w : ℝ) (i : ℕ) (hi : i < 3) :
    entry (coordinated b 1 (linear u w)) i =
      (∑ J ∈ (Finset.range 2).powersetCard i,
        entry (linear u w) (pairTally b 1 1 J)) / (Nat.choose 2 i : ℝ) := by
  rw [entry, dite_eq_left (show i < (coordinated b 1 (linear u w)).1 + 1 from hi)]
  rfl

/-- A coordinated pair with one parent of each type transmits type a in an environment
favoring type a and type A in an environment favoring type A. This is the middle
coefficient of the one-line, one-pair operation.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Definition 3.2(c)](https://arxiv.org/abs/2407.01242v2).

The paired law is evaluated on its two equally likely marked singleton subsets. -/
theorem pair_middle_coefficient (b : Bool) (u w : ℝ) :
    entry (coordinated b 1 (linear u w)) 1 = if b then w else u := by
  have hs : (Finset.range 2).powersetCard 1 = {{0}, {1}} := by decide
  rw [pair_entry b u w 1 (by decide), hs]
  have h0 : entry (linear u w) 0 = u := rfl
  have h1 : entry (linear u w) 1 = w := rfl
  cases b
  · have ht : pairTally false 1 1 {0} = 0 ∧ pairTally false 1 1 {1} = 0 := by decide
    norm_num [ht.1, ht.2, h0, Finset.sum_insert]
  · have ht : pairTally true 1 1 {0} = 1 ∧ pairTally true 1 1 {1} = 1 := by decide
    norm_num [ht.1, ht.2, h1, Finset.sum_insert]

/-- For one line, a paired parent operation evaluates the original linear test at the
endpoint-sized selection update. This is the conditioned-event Bernstein identity for
both selection directions, before mixing with the mark-dependent Bernoulli probability.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Lemma 4.5 and (4.14)](https://arxiv.org/abs/2407.01242v2).

Use the three coefficients for a marked subset of size zero, one or two. -/
theorem linear_pair_duality (b : Bool) (x u w : ℝ) :
    evaluate x (coordinated b 1 (linear u w)) =
      evaluate (environmentUpdate x (if b then 1 else -1)) (linear u w) := by
  have hs0 : (Finset.range 2).powersetCard 0 = {∅} := by decide
  have hs2 : (Finset.range 2).powersetCard 2 = {{0, 1}} := by decide
  have h0 : entry (coordinated b 1 (linear u w)) 0 = u := by
    rw [pair_entry b u w 0 (by decide), hs0]
    have ht : pairTally b 1 1 ∅ = 0 := by cases b <;> decide
    have he : entry (linear u w) 0 = u := rfl
    norm_num [ht, he]
  have h2 : entry (coordinated b 1 (linear u w)) 2 = w := by
    rw [pair_entry b u w 2 (by decide), hs2]
    have ht : pairTally b 1 1 {0,1} = 1 := by cases b <;> decide
    have he : entry (linear u w) 1 = w := rfl
    norm_num [ht, he]
  rw [evaluate_linear]
  unfold evaluate
  have hd : (coordinated b 1 (linear u w)).1 = 2 := rfl
  simp only [hd, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h2,
    pair_middle_coefficient]
  cases b <;> norm_num [basis, environmentUpdate] <;> ring

/-- On every quadratic moment test, positive neutral marks have the same dual change as
binary coalescence. It is the exact event identity before integrating over marks.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, §4.2 and equation (2.7)](https://arxiv.org/abs/2407.01242v2).

This combines the neutral quotient with the full merger identity for two lines. -/
theorem quadratic_neutral_duality (x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    neutralChange (fun y => evaluate y (momentVector 2)) x z / z ^ 2 =
      evaluate x (coalesce 2 (momentVector 2)) - evaluate x (momentVector 2) := by
  have h := full_merger_duality (momentVector 2) x
  change neutralChange (fun y => evaluate y (momentVector 2)) x 1 =
    evaluate x (coalesce 2 (momentVector 2)) - evaluate x (momentVector 2) at h
  rw [← h]
  simp only [evaluate_momentVector]
  rw [neutralQuotient_square x hz, neutralChange_square]
  ring

/-- Mixing the one-pair ancestral change with its mark-dependent probability gives
the exact signed environmental jump on a linear Bernstein test.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Lemma 4.5 and equation (4.14)](https://arxiv.org/abs/2407.01242v2).

The equality is the binomial mixture for a single line, derived here in both directions. -/
theorem linear_pair_mixture (b : Bool) (x z u w : ℝ) :
    (1 - z) * evaluate x (linear u w) + z * evaluate x (coordinated b 1 (linear u w)) =
      evaluate (environmentUpdate x (if b then z else -z)) (linear u w) := by
  rw [linear_pair_duality]
  cases b <;> simp [evaluate_linear, environmentUpdate] <;> ring

/-- Mixing the one-line forced color with the unmarked line gives the mutation map,
which does not have the extra factor of `x` in the selection increment.

Source: Cordero, Hummel and Véchambre, [arXiv:2407.01242v2, Lemma 4.6 and equation (2.1)](https://arxiv.org/abs/2407.01242v2).

This is the one-line version of the independent recoloring argument. -/
theorem linear_force_mixture (b : Bool) (x z u w : ℝ) (hz : 0 ≤ z) :
    (1 - z) * evaluate x (linear u w) + z * evaluate x (mutate b 1 (linear u w)) =
      evaluate (mutationUpdate x (if b then z else -z)) (linear u w) := by
  by_cases hz0 : z = 0
  · subst z
    simp [mutationUpdate]
  have hz' : ¬ 0 ≤ -z := by linarith [lt_of_le_of_ne hz (Ne.symm hz0)]
  rw [linear_force_duality]
  cases b <;> simp [evaluate_linear, mutationUpdate, hz, hz'] <;> ring

end Domains.Biology.PopulationGenetics.CoordinatedWrightFisher
