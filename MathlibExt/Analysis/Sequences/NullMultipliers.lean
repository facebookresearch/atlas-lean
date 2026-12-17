/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Testing bounded sequences by null multipliers

For an unbounded sequence, select terms exceeding successively larger squares in absolute
value. A multiplier that takes reciprocal values on the resulting blocks still tends to
zero, but too slowly to bound the product.
-/

public section

open Filter Set Topology Bornology

namespace Real

/-- **An unbounded sequence admits a positive null multiplier with unbounded product.**
If a real sequence $(a_n)_{n\ge0}$ has unbounded range, there exists a positive
nonincreasing real sequence $(b_n)_{n\ge0}$ tending to zero such that the range of
$(a_n b_n)_{n\ge0}$ is unbounded.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.12(b), p. 71, https://www.jirka.org/ra/. The exercise asks for an example
with nonconvergent product; the witness for every unbounded input, with monotone positive
weights and unbounded product, is derived here. -/
theorem exists_antitone_null_multiplier_of_unbounded {a : ℕ → ℝ} (ha : ¬ IsBounded (range a)) :
    ∃ b : ℕ → ℝ, Antitone b ∧ (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧
      ¬ IsBounded (range (fun n ↦ a n * b n)) := by
  classical
  have hf (k : ℕ) : ∃ᶠ n in atTop, ((k : ℝ) + 1) ^ 2 < ‖a n‖ := by
    by_contra! h
    have hev : ∀ᶠ n in atTop, ‖a n‖ ≤ ((k : ℝ) + 1) ^ 2 := by simpa [not_frequently] using h
    obtain ⟨C, hC⟩ := (isBoundedUnder_of_eventually_le hev).bddAbove_range
    apply ha
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hC (mem_range_self n)
  obtain ⟨i, hi, hlarge⟩ := Filter.extraction_forall_of_frequently hf
  -- `rank n` is the index of the first selected term at or beyond n.
  have exists_cover (n : ℕ) : ∃ k, n ≤ i k := ⟨n, hi.id_le n⟩
  let rank (n : ℕ) := Nat.find (exists_cover n)
  have hcover (n : ℕ) : n ≤ i (rank n) := Nat.find_spec (exists_cover n)
  have hm : Monotone rank := fun _ _ h ↦ Nat.find_min' (exists_cover _) (h.trans (hcover _))
  have hri (k : ℕ) : rank (i k) = k :=
    le_antisymm (Nat.find_min' _ le_rfl) (hi.le_iff_le.mp (hcover _))
  have hr : Tendsto rank atTop atTop := tendsto_atTop.mpr fun k ↦
    eventually_atTop.mpr ⟨i k, fun _ hn ↦ (hri k) ▸ hm hn⟩
  let b (n : ℕ) : ℝ := 1 / ((rank n : ℝ) + 1)
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  refine ⟨b, ?_, hb, tendsto_one_div_add_atTop_nhds_zero_nat.comp hr, ?_⟩
  · intro n m hnm; dsimp [b]; gcongr; exact hm hnm
  · intro hbounded
    obtain ⟨C, hC⟩ := hbounded.exists_norm_le
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    have hquot : |a (i k)| / ((k : ℝ) + 1) ≤ C := by
      simpa [b, hri, Real.norm_eq_abs, abs_of_pos hpos, div_eq_mul_inv] using
        hC _ (mem_range_self (i k))
    have hk' := (div_le_iff₀ hpos).mp hquot
    have hh := hlarge k
    rw [Real.norm_eq_abs] at hh
    nlinarith [mul_lt_mul_of_pos_right hk hpos]

/-- **Detecting boundedness with decreasing positive multipliers.**
A real sequence $(a_n)_{n\ge0}$ has bounded range if and only if, for every positive
nonincreasing real sequence $(b_n)_{n\ge0}$ tending to zero, the product sequence
$(a_n b_n)_{n\ge0}$ has a finite real limit.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.12(a,b), p. 71, https://www.jirka.org/ra/. Part (a) asks for a null product
with a bounded factor. The converse using a restricted test family is derived here. -/
theorem bounded_range_iff_convergent_products_antitone_null (a : ℕ → ℝ) :
    IsBounded (range a) ↔ ∀ b : ℕ → ℝ, Antitone b → (∀ n, 0 < b n) → Tendsto b atTop (𝓝 0) →
      ∃ c : ℝ, Tendsto (fun n ↦ a n * b n) atTop (𝓝 c) := by
  constructor
  · intro ha b _ _ hb
    obtain ⟨C, hC⟩ := ha.exists_norm_le
    exact ⟨0, isBoundedUnder_le_mul_tendsto_zero
      (isBoundedUnder_of_eventually_le (.of_forall fun n ↦ hC _ (mem_range_self n))) hb⟩
  · intro h
    by_contra hu
    obtain ⟨b, hm, hp, hb, hu'⟩ := exists_antitone_null_multiplier_of_unbounded hu
    obtain ⟨c, hc⟩ := h b hm hp hb
    exact hu' (Metric.isBounded_range_of_tendsto _ hc)

/-- **A bounded factor can destroy convergence to a nonzero limit.**
For any real sequence $(b_n)_{n\ge0}$ converging to $L\ne0$, there exists a bounded
real sequence $(a_n)_{n\ge0}$ such that $(a_n b_n)_{n\ge0}$ has no finite real limit.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.12(c), p. 71, https://www.jirka.org/ra/. The exercise asks for one example.
The choice of a bounded factor for each sequence with a prescribed nonzero limit is derived
here. -/
theorem exists_bounded_multiplier_of_nonzero_limit {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop (𝓝 L)) (hL : L ≠ 0) :
    ∃ a : ℕ → ℝ, IsBounded (range a) ∧ ¬ ∃ c : ℝ, Tendsto (fun n ↦ a n * b n) atTop (𝓝 c) := by
  let a (n : ℕ) : ℝ := if Even n then 0 else 1
  refine ⟨a, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩; unfold a; split <;> norm_num
  · rintro ⟨c, hc⟩
    have he : StrictMono (fun k : ℕ ↦ 2 * k) := by intro i j h; dsimp; omega
    have ho : StrictMono (fun k : ℕ ↦ 2 * k + 1) := by intro i j h; dsimp; omega
    have hz : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 c) := by
      simpa [Function.comp_def, a] using hc.comp he.tendsto_atTop
    have hone : Tendsto (fun k ↦ b (2 * k + 1)) atTop (𝓝 c) := by
      simpa [Function.comp_def, a] using hc.comp ho.tendsto_atTop
    exact hL ((tendsto_nhds_unique (hb.comp ho.tendsto_atTop) hone).trans
      (tendsto_nhds_unique hz tendsto_const_nhds))

/-- **An unbounded factor and a null factor can have a divergent product.**
There exist real sequences $(a_n)$ and $(b_n)$ with $a$ unbounded and $b_n\to0$ such
that $(a_n b_n)$ has no finite real limit.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.12(b), p. 71, https://www.jirka.org/ra/. The choice of counterexample is
derived here. -/
theorem exists_unbounded_mul_null_not_convergent :
    ∃ a b : ℕ → ℝ, ¬ IsBounded (range a) ∧ Tendsto b atTop (𝓝 0) ∧
      ¬ ∃ c : ℝ, Tendsto (fun n ↦ a n * b n) atTop (𝓝 c) := by
  have hnat : ¬ IsBounded (range (Nat.cast : ℕ → ℝ)) := by
    intro hb
    obtain ⟨C, hC⟩ := hb.bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt C
    exact hk.not_ge (hC (mem_range_self k))
  obtain ⟨b, _, _, hb, hu⟩ := exists_antitone_null_multiplier_of_unbounded hnat
  exact ⟨Nat.cast, b, hnat, hb, fun ⟨_, hc⟩ ↦ hu (Metric.isBounded_range_of_tendsto _ hc)⟩

/-- **A bounded factor and a factor with nonzero limit can have a divergent product.**
There exist real sequences $(a_n)$ and $(b_n)$ and a nonzero real number $L$ such that
$a$ is bounded, $b_n\to L$, and $(a_n b_n)$ has no finite real limit.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.12(c), p. 71, https://www.jirka.org/ra/. The choice of counterexample is
derived here. -/
theorem exists_bounded_mul_nonzero_limit_not_convergent :
    ∃ (a b : ℕ → ℝ) (L : ℝ), IsBounded (range a) ∧ L ≠ 0 ∧ Tendsto b atTop (𝓝 L) ∧
      ¬ ∃ c : ℝ, Tendsto (fun n ↦ a n * b n) atTop (𝓝 c) := by
  have hneg : (-2 : ℝ) ≠ 0 := by norm_num
  obtain ⟨a, ha, hprod⟩ := exists_bounded_multiplier_of_nonzero_limit
    (b := fun _ ↦ (-2 : ℝ)) tendsto_const_nhds hneg
  exact ⟨a, fun _ ↦ -2, -2, ha, hneg, tendsto_const_nhds, hprod⟩

end Real
