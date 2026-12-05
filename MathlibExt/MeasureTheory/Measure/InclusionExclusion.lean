/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.LinearCombination

/-!
# Exactly `g` of finitely many events

For finitely many measurable events $A_i$ and a finite measure $\mu$, inclusion–exclusion gives
the measure of the set of points that lie in exactly $g$ of the events in terms of the measures of
the intersections $\bigcap_{i \in J} A_i$:

$$\mu\{\omega : \#\{i : \omega \in A_i\} = g\} =
  \sum_{J,\ |J| \ge g} (-1)^{|J| - g} \binom{|J|}{g} \mu\Big(\bigcap_{i \in J} A_i\Big).$$

For $g = 0$ this is the measure of the points in none of the events, the complement form of
the inclusion–exclusion principle (`Finset.inclusion_exclusion_card_biUnion` counts a union of
finite sets).

## Main results

* `MeasureTheory.measureReal_setOf_ncard_eq`: the measure of the points in exactly `g` of
  finitely many measurable events, for a finite measure.

## Implementation notes

The identity holds pointwise for the indicator functions: a point in exactly $s$ of the events
contributes $\sum_{m} \binom{s}{m} (-1)^{m - g} \binom{m}{g}$ to the right side, which is
`1` for $s = g$ and `0` otherwise (`Nat.choose_mul` and the alternating sum of binomial
coefficients). Integrating the indicators gives the measures.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley (1968), Chapter IV, Section 3 (the realization of `m` among `N` events), equation (3.1).
-/

noncomputable section

namespace MeasureTheory

open Set

open Set

private lemma alt_choose_sum (s g : ℕ) :
    ∑ m ∈ Finset.range (s + 1), (s.choose m : ℝ) *
      (if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) else 0) =
        if s = g then 1 else 0 := by
  rcases lt_or_ge s g with h | h
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun m hm => ?_
    have : m < g := by simp at hm; omega
    simp [show ¬ g ≤ m by omega]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show g + t + 1 = g + (t + 1) by ring, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun m hm => by simp at hm; simp [show ¬ g ≤ m by omega]), zero_add]
    have : ∀ j ∈ Finset.range (t + 1), ((g + t).choose (g + j) : ℝ) *
        (if g ≤ g + j then (-1 : ℝ) ^ (g + j - g) * ((g + j).choose g : ℝ) else 0) =
          ((g + t).choose g : ℝ) * ((-1 : ℝ) ^ j * (t.choose j : ℝ)) := by
      intro j hj
      rw [ite_eq_left (by omega), show g + j - g = j by omega]
      have := Nat.choose_mul (n := g + t) (k := g + j) (s := g) (by omega)
      rw [show g + t - g = t by omega, show g + j - g = j by omega] at this
      have h' : ((g + t).choose (g + j) : ℝ) * ((g + j).choose g : ℝ) =
          ((g + t).choose g : ℝ) * (t.choose j : ℝ) := by exact_mod_cast this
      linear_combination (-1 : ℝ) ^ j * h'
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have halt : ∑ j ∈ Finset.range (t + 1), (-1 : ℝ) ^ j * (t.choose j : ℝ) =
        if t = 0 then 1 else 0 := by
      have := Int.alternating_sum_range_choose (n := t)
      exact_mod_cast this
    rw [halt]
    by_cases ht : t = 0
    · subst ht; simp
    · rw [ite_eq_right ht, ite_eq_right (by omega), mul_zero]


public section

/-- **Exactly `g` of finitely many events.** For a finite measure `μ`, measurable events
$A_i$ indexed by a finite type and $g \in \mathbb{N}$, inclusion–exclusion gives

$$\mu\{\omega : \#\{i : \omega \in A_i\} = g\} =
  \sum_{J,\ |J| \ge g} (-1)^{|J| - g} \binom{|J|}{g} \mu\Big(\bigcap_{i \in J} A_i\Big),$$

the sum running over the subsets `J` of the index type with at least `g` elements.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), Chapter IV, Section 3 (the realization of `m` among `N` events), equation (3.1),
stated there for discrete probability spaces. -/
theorem measureReal_setOf_ncard_eq {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : κ → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (g : ℕ) :
    μ.real {ω | {i | ω ∈ A i}.ncard = g} =
      ∑ J ∈ (Finset.univ : Finset κ).powerset with g ≤ J.card,
        (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) * μ.real (⋂ i ∈ J, A i) := by
  classical
  have hcount : ∀ ω, {i | ω ∈ A i}.ncard = (Finset.univ.filter fun i => ω ∈ A i).card := by
    intro ω
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  have hmeasS : MeasurableSet {ω | {i | ω ∈ A i}.ncard = g} := by
    have : {ω | {i | ω ∈ A i}.ncard = g} =
        (fun ω => ∑ i, (if ω ∈ A i then 1 else 0 : ℕ)) ⁻¹' {g} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, hcount, Finset.card_filter]
    rw [this]
    exact (Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hA i) measurable_const measurable_const) (measurableSet_singleton g)
  have hmeasJ : ∀ J : Finset κ, MeasurableSet (⋂ i ∈ J, A i) := fun J =>
    MeasurableSet.biInter J.countable_toSet fun i _ => hA i
  have hpt : ∀ ω, {ω | {i | ω ∈ A i}.ncard = g}.indicator (1 : Ω → ℝ) ω =
      ∑ J ∈ (Finset.univ : Finset κ).powerset with g ≤ J.card,
        (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) *
          (⋂ i ∈ J, A i).indicator (1 : Ω → ℝ) ω := by
    intro ω
    set S := Finset.univ.filter fun i => ω ∈ A i
    have hind : ∀ J : Finset κ, (⋂ i ∈ J, A i).indicator (1 : Ω → ℝ) ω =
        if J ⊆ S then 1 else 0 := by
      intro J
      by_cases hJ : J ⊆ S
      · rw [ite_eq_left hJ, indicator_of_mem]
        · rfl
        · exact mem_iInter₂.2 fun i hi => by simpa [S] using hJ hi
      · rw [ite_eq_right hJ, indicator_of_notMem]
        intro hmem
        exact hJ fun i hi => by simpa [S] using mem_iInter₂.1 hmem i hi
    simp_rw [hind, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not _ (fun J => J ⊆ S)]
    rw [Finset.sum_eq_zero (s := Finset.filter (fun J => ¬ J ⊆ S) _)
      (fun J hJ => by simp only [Finset.mem_filter] at hJ; simp [hJ.2]), add_zero]
    have hfil : Finset.filter (fun J => J ⊆ S) (Finset.univ : Finset κ).powerset = S.powerset := by
      ext J; simp
    rw [hfil]
    have : ∀ J ∈ S.powerset, (if g ≤ J.card then
        (if J ⊆ S then (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) else 0) else 0) =
          (fun m => if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) else 0) J.card := by
      intro J hJ
      rw [ite_eq_left (Finset.mem_powerset.1 hJ)]
    rw [Finset.sum_congr rfl this,
      Finset.sum_powerset_apply_card
        (fun m => if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) else 0)]
    simp_rw [nsmul_eq_mul]
    rw [alt_choose_sum]
    by_cases h : S.card = g
    · rw [ite_eq_left h, indicator_of_mem (by simp only [mem_ofPred_eq, hcount]; exact h)]
      rfl
    · rw [ite_eq_right h, indicator_of_notMem (by simp only [mem_ofPred_eq, hcount]; exact h)]
  calc μ.real {ω | {i | ω ∈ A i}.ncard = g}
      = ∫ ω, {ω | {i | ω ∈ A i}.ncard = g}.indicator (1 : Ω → ℝ) ω ∂μ :=
        (integral_indicator_one hmeasS).symm
    _ = ∫ ω, ∑ J ∈ (Finset.univ : Finset κ).powerset with g ≤ J.card,
          (-1 : ℝ) ^ (J.card - g) * (J.card.choose g : ℝ) *
            (⋂ i ∈ J, A i).indicator (1 : Ω → ℝ) ω ∂μ := by
        congr 1; funext ω; exact hpt ω
    _ = _ := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun J _ => ?_
          rw [integral_const_mul, integral_indicator_one (hmeasJ J)]
        · intro J _
          exact ((integrable_const (1 : ℝ)).indicator (hmeasJ J)).const_mul _

end

end MeasureTheory

end
