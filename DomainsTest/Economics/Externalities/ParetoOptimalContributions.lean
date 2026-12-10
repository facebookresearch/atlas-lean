/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.ParetoOptimalContributions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A profile that changes some player's weighted payoff leaves some player strictly worse off. On
two players with benefits `2 Q`, costs shared in proportion to contributions (`c i q = q i * Q`,
so the total cost is `Q ^ 2`) and the optimum `QStar = 2`, contributing `1` each keeps the total
at the optimum; contributing `1 / 2` and `1` instead raises player `0`'s weighted payoff and lowers
player `1`'s. -/

open MathlibExt.GameTheory.DiscountedRepeatedGame Domains.Economics.LinearCompensation

namespace ParetoOptimalContributionsTest

variable {ι : Type*} [Fintype ι]

-- The equivalent form: a profile that changes some player's weighted payoff makes some player
-- strictly worse off.
example {f : ι → ℝ → ℝ} {c : ι → (ι → ℝ) → ℝ} {g : ℝ → ℝ} {QStar : ℝ} {w : ℕ → ℝ}
    (hshare : ∀ q : ι → ℝ, ∑ i, c i q = g (∑ i, q i))
    (hopt : ∀ Q, ∑ i, f i Q - g Q ≤ ∑ i, f i QStar - g QStar) (hw : ∀ r, 0 < w r)
    {σ τ : Policy (fun _ : ι => ℝ)} {h : History (fun _ : ι => ℝ)}
    (hσ : ∀ r, ∑ i, σ (historyAt σ h r) i = QStar)
    (hsσ : ∀ i, Summable fun r => w r * periodPayoff f c (σ (historyAt σ h r)) i)
    (hsτ : ∀ i, Summable fun r => w r * periodPayoff f c (τ (historyAt τ h r)) i) {k : ι}
    (hk : weightedPayoff f c w τ h k ≠ weightedPayoff f c w σ h k) :
    ∃ j, weightedPayoff f c w τ h j < weightedPayoff f c w σ h j := by
  by_contra hno
  push Not at hno
  exact hk (weightedPayoff_eq_of_le_of_total_eq hshare hopt hw hσ hsσ hsτ hno k)

/-- Benefits `2 Q` for both players. -/
private def benefit (_ : Fin 2) (Q : ℝ) : ℝ := 2 * Q

/-- Costs in proportion to contributions: `c i q = q i * Q`. -/
private def cost (i : Fin 2) (q : Fin 2 → ℝ) : ℝ := q i * ∑ j, q j

private theorem share (q : Fin 2 → ℝ) : ∑ i, cost i q = (fun Q => Q ^ 2) (∑ i, q i) := by
  simp only [cost, ← Finset.sum_mul]
  ring

private theorem optimum (Q : ℝ) :
    ∑ i, benefit i Q - Q ^ 2 ≤ ∑ i, benefit i 2 - (2 : ℝ) ^ 2 := by
  simp only [benefit, Fin.sum_univ_two]
  nlinarith [sq_nonneg (Q - 2)]

/-- Contributing `1` each, after every history. -/
private def stay : Policy (fun _ : Fin 2 => ℝ) := fun _ => ![1, 1]

/-- Contributing `1 / 2` and `1`, after every history. -/
private noncomputable def shift : Policy (fun _ : Fin 2 => ℝ) := fun _ => ![1 / 2, 1]

private theorem weightedPayoff_stay (i : Fin 2) :
    weightedPayoff benefit cost (fun r => (1 / 2 : ℝ) ^ r) stay [] i =
      2 * periodPayoff benefit cost ![1, 1] i := by
  change ∑' r : ℕ, (1 / 2 : ℝ) ^ r * periodPayoff benefit cost ![1, 1] i = _
  rw [tsum_mul_right, tsum_geometric_two]

private theorem weightedPayoff_shift (i : Fin 2) :
    weightedPayoff benefit cost (fun r => (1 / 2 : ℝ) ^ r) shift [] i =
      2 * periodPayoff benefit cost ![1 / 2, 1] i := by
  change ∑' r : ℕ, (1 / 2 : ℝ) ^ r * periodPayoff benefit cost ![1 / 2, 1] i = _
  rw [tsum_mul_right, tsum_geometric_two]

-- Contributing `1` each keeps the total at the optimum `2`, and gives each player `4`.
example : (∀ r, ∑ i, stay (historyAt stay [] r) i = 2) ∧
    weightedPayoff benefit cost (fun r => (1 / 2 : ℝ) ^ r) stay [] 0 = 4 ∧
    weightedPayoff benefit cost (fun r => (1 / 2 : ℝ) ^ r) stay [] 1 = 4 := by
  refine ⟨fun r => by norm_num [stay, Fin.sum_univ_two], ?_, ?_⟩ <;>
    rw [weightedPayoff_stay] <;> norm_num [periodPayoff, benefit, cost, Fin.sum_univ_two]

-- Contributing `1 / 2` and `1` raises player `0`'s weighted payoff to `9 / 2` and lowers player
-- `1`'s to `3`, as the theorem requires.
example : weightedPayoff benefit cost (fun r => (1 / 2 : ℝ) ^ r) shift [] 0 = 9 / 2 ∧
    weightedPayoff benefit cost (fun r => (1 / 2 : ℝ) ^ r) shift [] 1 = 3 := by
  constructor <;>
    rw [weightedPayoff_shift] <;> norm_num [periodPayoff, benefit, cost, Fin.sum_univ_two]

-- The hypotheses of the theorem hold for `stay` and `shift`, so `shift` cannot give every player
-- at least what `stay` gives.
example : ¬ ∀ i, weightedPayoff benefit cost (fun r => (1 / 2 : ℝ) ^ r) stay [] i ≤
    weightedPayoff benefit cost (fun r => (1 / 2 : ℝ) ^ r) shift [] i := by
  intro hle
  have hs1 : ∀ i, Summable fun r : ℕ =>
      (1 / 2 : ℝ) ^ r * periodPayoff benefit cost (stay (historyAt stay [] r)) i :=
    fun i => summable_geometric_two.mul_right (periodPayoff benefit cost ![1, 1] i)
  have hs2 : ∀ i, Summable fun r : ℕ =>
      (1 / 2 : ℝ) ^ r * periodPayoff benefit cost (shift (historyAt shift [] r)) i :=
    fun i => summable_geometric_two.mul_right (periodPayoff benefit cost ![1 / 2, 1] i)
  have h1 := weightedPayoff_eq_of_le_of_total_eq (g := fun Q => Q ^ 2) share optimum
    (fun r => by positivity) (fun r => by norm_num [stay, Fin.sum_univ_two]) hs1 hs2 hle 1
  rw [weightedPayoff_stay, weightedPayoff_shift] at h1
  norm_num [periodPayoff, benefit, cost, Fin.sum_univ_two] at h1

end ParetoOptimalContributionsTest
