/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.StochasticImmunotherapy
import Mathlib.Tactic.NormNum

/-!
# Tests for the individual-based immunotherapy model

A concrete parameter set with one genotype, two phenotypes (`true`, `false`), one T-cell type and
one cytokine type witnesses the hypotheses of `Params`. The tests evaluate the competition-reduced
birth rate, the event rates, the reaction network, the rates at scale `K` and the vector field of
the large-population system, with positive and negative cases, and check solutions of the system:
the zero solution, a constant that is not a solution, and the existence and uniqueness theorems.
-/

@[expose] public section

open Domains.Biology.CancerGenomics.StochasticImmunotherapy
open MathlibExt.Biology.Dynamics

namespace DomainsTest.Biology.CancerGenomics.StochasticImmunotherapy

/-- A concrete parameter set: one genotype, phenotypes `true` and `false`, one T-cell type and
one cytokine type. T cells kill and are stimulated by phenotype `true` only. -/
noncomputable def ex : Params Unit Bool Unit Unit where
  b _ := 2
  d _ := 1
  c _ _ := 0
  cb _ _ := 1
  t _ p := if p then 3 else 0
  lkill _ _ _ := 2
  s _ p p' := if p = p' then 0 else 1
  sw _ _ _ _ := 1
  μ _ := 1 / 2
  m _ p _ p' := if p = p' then 0 else 1
  bT _ := 1
  dT _ := 2
  bTP _ p := if p then 1 else 0
  lprod _ _ _ := 1
  dW _ := 1
  d_nonneg _ := by norm_num
  c_nonneg _ _ := le_rfl
  t_nonneg _ p := by cases p <;> norm_num
  s_nonneg _ p p' := by split_ifs <;> norm_num
  sw_nonneg _ _ _ _ := by norm_num
  μ_nonneg _ := by norm_num
  μ_le_one _ := by norm_num
  m_nonneg _ p _ p' := by split_ifs <;> norm_num
  bT_nonneg _ := by norm_num
  dT_nonneg _ := by norm_num
  bTP_nonneg _ p := by cases p <;> norm_num
  dW_nonneg _ := by norm_num

/-- Rescaled abundances: every cancer type at `1 / 2`, T cells and cytokines at `1`. -/
noncomputable def half : Trait Unit Bool Unit Unit → ℝ
  | .cancer _ _ => 1 / 2
  | .tcell _ => 1
  | .cytokine _ => 1

/-- Rescaled abundances: every cancer type at `2`, T cells and cytokines at `1`. -/
noncomputable def crowded : Trait Unit Bool Unit Unit → ℝ
  | .cancer _ _ => 2
  | .tcell _ => 1
  | .cytokine _ => 1

/-! ### Traits and events -/

example : Trait.equivSum (Trait.cancer () true : Trait Unit Bool Unit Unit) = .inl ((), true) :=
  rfl

example : (Trait.equivSum (Trait.tcell () : Trait Unit Bool Unit Unit)).isLeft = false := rfl

example : Event.equivSum (Event.decay () : Event Unit Bool Unit Unit) =
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) := rfl

example : Fintype.card (Trait Unit Bool Unit Unit) = 4 := by
  rw [Fintype.card_congr Trait.equivSum]
  simp

example : Fintype.card (Event Unit Bool Unit Unit) = 19 := by
  rw [Fintype.card_congr Event.equivSum]
  simp

example (f : Trait Unit Bool Unit Unit → ℝ) :
    ∑ i, f i = f (.cancer () true) + f (.cancer () false) + f (.tcell ()) + f (.cytokine ()) := by
  rw [Trait.sum_eq]
  simp [add_assoc]

/-! ### Rates -/

-- positive: below the competition threshold the net birth rate is positive
example : ex.netBirth half true = 1 := by
  simp [Params.netBirth, ex, half]
  norm_num

-- negative: above it the net birth rate is negative
example : ex.netBirth crowded true = -2 := by
  simp [Params.netBirth, ex, crowded]
  norm_num

example : ex.rate (.birth () true) half = 1 / 4 := by
  simp [Params.rate, Params.netBirth, ex, half]
  norm_num

-- a negative net birth rate gives no birth and acts as extra death
example : ex.rate (.birth () true) crowded = 0 := by
  simp [Params.rate, Params.netBirth, ex, crowded]

example : ex.rate (.death () true) crowded = 6 := by
  simp [Params.rate, Params.netBirth, ex, crowded]
  norm_num

example : ex.rate (.mutation () true () false) half = 1 / 4 := by
  simp [Params.rate, Params.netBirth, ex, half]
  norm_num

example : ex.rate (.mutation () true () true) half = 0 := by
  simp [Params.rate, ex, half]

example : ex.rate (.kill () () true) half = 3 / 2 := by
  simp [Params.rate, ex, half]
  norm_num

example : ex.rate (.kill () () false) half = 0 := by
  simp [Params.rate, ex, half]

example : ex.rate (.switch () true false) half = 1 := by
  simp [Params.rate, ex, half]
  norm_num

example : ex.rate (.stimulation () () true) half = 1 / 2 := by
  simp [Params.rate, ex, half]

example : ex.rate (.stimulation () () false) half = 0 := by
  simp [Params.rate, ex, half]

example : ex.rate (.tcellBirth ()) half = 1 ∧ ex.rate (.tcellDeath ()) half = 2 ∧
    ex.rate (.decay ()) half = 1 := by
  simp [Params.rate, ex, half]

example (r : Event Unit Bool Unit Unit) : LocallyLipschitz (ex.rate r) :=
  ex.locallyLipschitz_rate r

/-! ### The reaction network and the rates at scale `K` -/

example : ex.network.src (.kill () () true) (.tcell ()) = 1 ∧
    ex.network.src (.kill () () true) (.cancer () true) = 1 ∧
    ex.network.prod (.kill () () true) (.cytokine ()) = 2 ∧
    ex.network.prod (.kill () () true) (.cancer () true) = 0 := by
  simp [Params.network, Params.unit, Params.release, ex]

example : ex.network.src (.birth () true) (.cancer () false) = 0 ∧
    ex.network.prod (.birth () true) (.cancer () true) = 2 := by
  simp [Params.network, Params.unit]

example : ex.network.prod (.stimulation () () true) (.tcell ()) = 2 ∧
    ex.network.prod (.stimulation () () true) (.cytokine ()) = 1 ∧
    ex.network.prod (.switch () true false) (.cancer () false) = 1 := by
  simp [Params.network, Params.unit, Params.release, ex]

example : Params.unit (G := Unit) (P := Bool) (Z := Unit) (W := Unit) (.tcell ()) (.tcell ()) = 1
    ∧ Params.unit (G := Unit) (P := Bool) (Z := Unit) (W := Unit) (.tcell ()) (.cytokine ()) = 0
    := by
  simp [Params.unit]

example : Params.release (G := Unit) (P := Bool) (Z := Unit) (W := Unit) ex.lkill () true
    (.cytokine ()) = 2 ∧
    Params.release (G := Unit) (P := Bool) (Z := Unit) (W := Unit) ex.lkill () true
      (.tcell ()) = 0 := by
  simp [Params.release, ex]

/-- Counts: one cell of each cancer type, one T cell and one cytokine molecule. -/
def ones : Trait Unit Bool Unit Unit → ℕ := fun _ => 1

-- at scale `K = 2` the counts `1` are the rescaled abundances `1 / 2`
example : ex.countRate 2 (.kill () () true) ones = 3 / 2 := by
  simp [Params.countRate, Params.rate, StochasticCRNLLN.scaled, ex, ones]
  norm_num

example : ex.countRate 0 (.kill () () true) ones = 0 := by
  simp [Params.countRate]

example : ex.countRate 3 (.kill () () true) (fun _ => 0) = 0 := by
  simp [Params.countRate, Params.rate, StochasticCRNLLN.scaled]

example (K : ℕ) : (ex.chain K).propensity = ex.countRate K ∧ (ex.chain K).network = ex.network :=
  ⟨rfl, rfl⟩

example : (ex.chain 2).propensity (.tcellDeath ()) ones = 2 := by
  change ex.countRate 2 (.tcellDeath ()) ones = 2
  simp [Params.countRate, Params.rate, StochasticCRNLLN.scaled, ex, ones]

/-! ### The large-population system -/

example : ex.sourceField (fun _ => 1) (.cancer () true) = -4 := by
  simp [Params.sourceField, Params.netBirth, ex]
  norm_num

example : ex.sourceField (fun _ => 1) (.tcell ()) = 0 := by
  simp [Params.sourceField, ex]
  norm_num

example : ex.sourceField (fun _ => 1) (.cytokine ()) = 6 := by
  simp [Params.sourceField, ex]
  norm_num

example (n : Trait Unit Bool Unit Unit → ℝ) (i : Trait Unit Bool Unit Unit) :
    ∑ r, ex.rate r n * StochasticCRNLLN.reactionVector ex.network r i = ex.sourceField n i :=
  ex.drift_eq n i

theorem sourceField_zero (i : Trait Unit Bool Unit Unit) :
    ex.sourceField (fun _ => 0) i = 0 := by
  cases i <;> simp [Params.sourceField, Params.netBirth]

-- positive: the zero function is a solution
theorem isSolution_zero : ex.IsSolution fun _ _ => 0 := fun t _ i => by
  change HasDerivAt (fun _ => (0 : ℝ)) (ex.sourceField (fun _ => 0) i) t
  rw [sourceField_zero]
  exact hasDerivAt_const t 0

-- negative: the constant function `1` is not a solution
example : ¬ ex.IsSolution fun _ _ => 1 := by
  intro h
  have h1 := (h 0 le_rfl (.cancer () true)).deriv
  have h2 : deriv (fun _ : ℝ => (1 : ℝ)) 0 = 0 := deriv_const _ _
  have h3 : ex.sourceField (fun _ => 1) (.cancer () true) = -4 := by
    simp [Params.sourceField, Params.netBirth, ex]
    norm_num
  rw [h1, h2] at *
  linarith

example : ∃ x : ℝ → Trait Unit Bool Unit Unit → ℝ, ex.IsSolution x ∧ x 0 = (fun _ => 1) ∧
    ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i :=
  ex.exists_isSolution (fun _ _ => zero_le_one) fun _ => zero_le_one

example {x : ℝ → Trait Unit Bool Unit Unit → ℝ} (hx : ex.IsSolution x) (h0 : x 0 = 0) {t : ℝ}
    (ht : 0 ≤ t) : x t = 0 :=
  hx.eq_of_eq isSolution_zero h0 ht

example : StochasticCRNLLN.IsSolution ex.network ex.rate fun _ _ => 0 :=
  isSolution_zero.toCRN

end DomainsTest.Biology.CancerGenomics.StochasticImmunotherapy
