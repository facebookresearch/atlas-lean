/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.MaximinShareProportional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the proportional bound and scaling of the maximin share

Two agents share three goods worth `1`, `1` and `2`: the maximin share is `2`, the proportional
share, and scaling and both normalizations behave as stated. With one good worth `1` the maximin
share `0` lies below the proportional share `1/2`; with no goods it is `0`; and a good of negative
value is allowed.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.FairDivision.MaximinShareProportional

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- Both agents value goods `0` and `1` at `1` and good `2` at `2`. -/
def v₀ (_ : Fin 2) (g : Fin 3) : ℝ := if g = 2 then 2 else 1

/-- Goods `0` and `1` go to agent `0`, good `2` to agent `1`. -/
def A₀ (g : Fin 3) : Fin 2 := if g = 2 then 1 else 0

private theorem bundle_A₀_zero : bundle A₀ 0 = {0, 1} := by decide
private theorem bundle_A₀_one : bundle A₀ 1 = {2} := by decide

-- The maximin share of the first instance is the proportional share `4 / 2 = 2`.
theorem maximinShare_v₀ (i : Fin 2) : maximinShare v₀ i = 2 := by
  apply le_antisymm
  · have h := (maximinShare_le_proportional_and_scaling v₀).1 i
    norm_num [v₀, Fin.sum_univ_succ] at h
    linarith
  · have hA : ∀ j, 2 ≤ bundleValue v₀ i (bundle A₀ j) := Fin.forall_fin_two.mpr
      ⟨by rw [bundle_A₀_zero]; norm_num [bundleValue, v₀],
        by rw [bundle_A₀_one]; norm_num [bundleValue, v₀]⟩
    obtain ⟨j, hj⟩ := exists_le_maximinShare v₀ i A₀
    exact (hA j).trans hj

-- Tripling agent `0`'s valuation alone triples its maximin share.
example : maximinShare (Function.update v₀ 0 fun g => 3 * v₀ 0 g) 0 = 6 := by
  rw [(maximinShare_le_proportional_and_scaling v₀).2.1 _ 0 3 (by norm_num)
    (fun g => by simp), maximinShare_v₀]
  norm_num

-- Both normalizations exist for the first instance.
example : ∃ c : Fin 2 → ℝ, (∀ i, 0 < c i) ∧ ∀ i, maximinShare (fun j g => c j * v₀ j g) i = 1 := by
  obtain ⟨c, hc, h⟩ := (maximinShare_le_proportional_and_scaling v₀).2.2.1
  exact ⟨c, hc, fun i => h i (by rw [maximinShare_v₀]; norm_num)⟩

example : ∃ c : Fin 2 → ℝ, (∀ i, 0 < c i) ∧ ∀ i, ∑ g, c i * v₀ i g = 2 := by
  obtain ⟨c, hc, h⟩ := (maximinShare_le_proportional_and_scaling v₀).2.2.2
  exact ⟨c, hc, fun i => by simpa using h i (by rw [maximinShare_v₀]; norm_num)⟩

/-- Both agents value a single good at `1`. -/
def v₁ (_ : Fin 2) (_ : Fin 1) : ℝ := 1

-- One good and two agents: some bundle is empty, so the maximin share is `0`, below the
-- proportional share `1 / 2`.
example (i : Fin 2) : maximinShare v₁ i = 0 ∧ maximinShare v₁ i < (∑ g, v₁ i g) / 2 := by
  have h0 : maximinShare v₁ i = 0 := by
    apply le_antisymm
    · obtain ⟨A, hA⟩ := exists_forall_maximinShare_le v₁ i
      have hempty : bundle A (A 0 + 1) = ∅ := by
        ext g
        fin_cases g
        simp [bundle]
      simpa [hempty, bundleValue_empty] using hA (A 0 + 1)
    · obtain ⟨j, hj⟩ := exists_le_maximinShare v₁ i (fun _ => 0)
      exact le_trans (Finset.sum_nonneg fun g _ => by norm_num [v₁]) hj
  refine ⟨h0, ?_⟩
  rw [h0]
  norm_num [v₁]

-- With no goods every bundle is empty and the maximin share is `0`.
example (v : Fin 3 → Fin 0 → ℝ) (i : Fin 3) : maximinShare v i = 0 := by
  apply le_antisymm
  · simpa using (maximinShare_le_proportional_and_scaling v).1 i
  · obtain ⟨j, hj⟩ := exists_le_maximinShare v i (fun g => g.elim0)
    rwa [Finset.eq_empty_of_isEmpty (bundle _ j), bundleValue_empty] at hj

-- A good of negative value is allowed: the bound still holds.
example : maximinShare (fun (_ : Fin 2) (_ : Fin 1) => (-1 : ℝ)) 0 ≤ -1 / 2 := by
  simpa using (maximinShare_le_proportional_and_scaling
    (fun (_ : Fin 2) (_ : Fin 1) => (-1 : ℝ))).1 0

end MathlibExtTest.GameTheory.FairDivision.MaximinShareProportional
