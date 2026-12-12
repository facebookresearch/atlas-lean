/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MoranFrequencyDependent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the fixation probability of a frequency-dependent Moran process

A birth–death chain on `{0, 1, 2}` with `α 1 = 1/3` and `β 1 = 1/6`, whose fixation probability
from `1` is `2/3`, and the recurrence of its fixation probabilities; the step probabilities of
the Moran process with `N = 3` and the fitnesses `f₁ = 1`, `f₂ = 5/2`, `g₁ = 5/2`, `g₂ = 3` of
a game with payoff matrix `!![4, 1; 3, 2]` and full intensity of selection, whose single mutant
fixes with probability `2/13`; constant fitness, where the chain is the Moran chain and the
fixation probability is `4/7` for `r = 2`, `N = 3` and `1/4` for `r = 1`, `N = 4`.
-/

@[expose] public section

open Filter Finset
open scoped Topology
open MathlibExt.Probability MathlibExt.Biology.PopulationGenetics.Moran
open Domains.Biology.PopulationGenetics.MoranFrequencyDependent

namespace DomainsTest.Biology.PopulationGenetics.MoranFrequencyDependent

/-! ### A birth–death chain on `{0, 1, 2}` -/

-- Up-step probability `1/3` and down-step probability `1/6` at the state `1`, and `0` at the
-- endpoints.
noncomputable def α : ℕ → ℝ := fun i => if i = 1 then 1 / 3 else 0

noncomputable def β : ℕ → ℝ := fun i => if i = 1 then 1 / 6 else 0

theorem hαβ : ∀ i, 1 ≤ i → i < 2 → 0 < α i ∧ 0 < β i ∧ α i + β i ≤ 1 := by
  intro i h1 h2
  obtain rfl : i = 1 := by omega
  norm_num [α, β]

-- The single mutant reaches `2` with probability `1 / (1 + β 1 / α 1) = 2/3`.
example : Tendsto (fun n => (Matrix.of (BirthDeathChain.prob α β 2) ^ n) 1 (Fin.last 2)) atTop
    (𝓝 (2 / 3)) := by
  have h := ((fixation_product_formula (N := 2) (by norm_num)).1 α β hαβ (by simp [α])
    (by simp [β]) (by simp [α]) (by simp [β])).1
  have hv : (1 : ℝ) / (1 + ∑ k ∈ Icc 1 (2 - 1), ∏ i ∈ Icc 1 k, β i / α i) = 2 / 3 := by
    norm_num [α, β]
  rw [hv] at h
  exact h

-- The fixation probabilities `x 0 = 0`, `x 1 = 2/3` and `x 2 = 1` satisfy the recurrence
-- `x 2 - x 1 = (β 1 / α 1) (x 1 - x 0)`.
example : ∃ x : ℕ → ℝ, x 0 = 0 ∧ x 1 = 2 / 3 ∧ x 2 = 1 ∧
    x 2 - x 1 = β 1 / α 1 * (x 1 - x 0) := by
  have h := (fixation_product_formula (N := 2) (by norm_num)).1 α β hαβ (by simp [α])
    (by simp [β]) (by simp [α]) (by simp [β])
  obtain ⟨x, hx, h0, h2, hrec⟩ := h.2
  have hv : (1 : ℝ) / (1 + ∑ k ∈ Icc 1 (2 - 1), ∏ i ∈ Icc 1 k, β i / α i) = 2 / 3 := by
    norm_num [α, β]
  have h1 : x 1 = 2 / 3 := by
    rw [← hv]
    exact tendsto_nhds_unique (hx 1 (by norm_num)) h.1
  exact ⟨x, h0, h1, h2, hrec 1 le_rfl (by norm_num)⟩

/-! ### A frequency-dependent Moran process with `N = 3` -/

-- The fitnesses `f i = (4 (i - 1) + 1 (3 - i)) / 2` and `g i = (3 i + 2 (3 - i - 1)) / 2` of a
-- game with payoff matrix `!![4, 1; 3, 2]` at full intensity of selection: `f 1 = 1`,
-- `f 2 = 5/2`, `g 1 = 5/2` and `g 2 = 3`.
noncomputable def f : ℕ → ℝ := fun i => (4 * ((i : ℝ) - 1) + (3 - i)) / 2

noncomputable def g : ℕ → ℝ := fun i => (3 * i + 2 * (3 - (i : ℝ) - 1)) / 2

theorem hfg : ∀ i, 1 ≤ i → i < 3 → 0 < f i ∧ 0 < g i := by
  intro i h1 h3
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> norm_num [f, g]

-- With one mutant the step probabilities are `1/9` and `5/18`, in the ratio `g 1 / f 1 = 5/2`.
example : upProb 3 f g 1 = 1 / 9 ∧ downProb 3 f g 1 = 5 / 18 := by
  norm_num [upProb, downProb, f, g]

example : downProb 3 f g 1 / upProb 3 f g 1 = g 1 / f 1 :=
  ((fixation_product_formula (N := 3) (by norm_num)).2.1 f g hfg).1 1 le_rfl (by norm_num)
    |>.2.2.2

-- A single mutant fixes with probability `1 / (1 + g₁/f₁ + g₁ g₂/(f₁ f₂)) = 2/13`.
example : Tendsto (fun n => (Matrix.of (BirthDeathChain.prob (upProb 3 f g) (downProb 3 f g) 3) ^
    n) 1 (Fin.last 3)) atTop (𝓝 (2 / 13)) := by
  have h := ((fixation_product_formula (N := 3) (by norm_num)).2.1 f g hfg).2
  have hv : (1 : ℝ) / (1 + ∑ k ∈ Icc 1 (3 - 1), ∏ i ∈ Icc 1 k, g i / f i) = 2 / 13 := by
    rw [show Icc 1 (3 - 1) = {1, 2} by decide, sum_pair (by norm_num),
      show Icc 1 2 = {1, 2} by decide, show Icc 1 1 = {1} by decide, prod_pair (by norm_num),
      prod_singleton]
    norm_num [f, g]
  rw [hv] at h
  exact h

/-! ### Constant fitness -/

-- For constant fitnesses the chain is the Moran chain with mutant relative fitness `r`.
example (N : ℕ) (r : ℝ) :
    BirthDeathChain.prob (upProb N (fun _ => r) (fun _ => 1))
      (downProb N (fun _ => r) (fun _ => 1)) N = moranProb r N :=
  prob_const_eq_moranProb N r

-- For `r = 2` and `N = 3` a single mutant fixes with probability `(1 - 1/2)/(1 - 1/8) = 4/7`,
-- the value `1 / (1 + 1/2 + 1/4)` of the product formula.
example : Tendsto (fun n => (Matrix.of (BirthDeathChain.prob (upProb 3 (fun _ => 2) (fun _ => 1))
    (downProb 3 (fun _ => 2) (fun _ => 1)) 3) ^ n) 1 (Fin.last 3)) atTop (𝓝 (4 / 7)) := by
  have h := ((fixation_product_formula (N := 3) (by norm_num)).2.2 2 (by norm_num)).2.1
  have hv : moranFixation 2 3 1 = 4 / 7 := by norm_num [moranFixation]
  rw [hv] at h
  exact h

example : (1 : ℝ) / (1 + ∑ k ∈ Icc 1 (3 - 1), ∏ _i ∈ Icc 1 k, 1 / 2) = 4 / 7 := by
  rw [show Icc 1 (3 - 1) = {1, 2} by decide, sum_pair (by norm_num),
    show Icc 1 2 = {1, 2} by decide, show Icc 1 1 = {1} by decide, prod_pair (by norm_num),
    prod_singleton]
  norm_num

-- For `r = 1` and `N = 4` the fixation probability is `1/4`.
example : moranFixation 1 4 1 = 1 / 4 := by
  rw [((fixation_product_formula (N := 4) (by norm_num)).2.2 1 one_pos).2.2.2 rfl]
  norm_num

end DomainsTest.Biology.PopulationGenetics.MoranFrequencyDependent
