/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.ThresholdLinear.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gain and stationary states of a soft winner-take-all circuit

We distinguish expansion of perturbations from motion of a particular trajectory. In the
minimal circuit, the projected Jacobian can be positive definite at a strictly active
stationary state, even with unequal inputs and negative divergence for every switch mask.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.SoftWTA

open Matrix ThresholdLinear

/-- For two excitatory units and one common inhibitory unit, `weights α β₁ β₂` has
excitatory diagonal `α`, no lateral excitation, inhibitory feedback `−β₁` and drive `β₂`
from either excitatory unit to the inhibitory unit, which has no self-coupling. The entries
are defined for real parameters without sign restrictions.

Sources: Rutishauser, Slotine and Douglas (2015), Eq. (4),
https://doi.org/10.1371/journal.pcbi.1004039. -/
def weights (α β₁ β₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![α, 0, -β₁; 0, α, -β₁; β₂, β₂, 0]

/-- For a nonnegative feedback product `p` and self-excitation `α < 2√p`, the denominator
`1 − α + p` of the single-winner gain is strictly positive.

Sources: Rutishauser, Slotine and Douglas (2015), Eqs. (3), (18),
https://doi.org/10.1371/journal.pcbi.1004039; the denominator bound is derived here. -/
theorem gainDenominator_pos {α p : ℝ} (hp : 0 ≤ p) (hα : α < 2 * Real.sqrt p) :
    0 < 1 - α + p := by
  nlinarith [Real.sq_sqrt hp, sq_nonneg (Real.sqrt p - 1)]

/-- With unit leaks, no lateral excitation, one excitatory winner, positive constant input `I`,
nonnegative inhibitory drive `β₂`, and `1 − α + β₁β₂ > 0`, the rectified steady-state equations
for the winner's rate `x` and the inhibitor's rate `y` hold exactly when `x = I/(1 − α + β₁β₂)`
and `y = β₂ x`. This is conditional on the other excitatory units being silent; it does not
assert that arbitrary initial states select this winner.

Sources: Rutishauser, Slotine and Douglas (2015), Eqs. (1)–(3),
https://doi.org/10.1371/journal.pcbi.1004039. -/
theorem singleWinner_equilibrium_iff {α β₁ β₂ I x y : ℝ} (hI : 0 < I) (hβ : 0 ≤ β₂)
    (hd : 0 < 1 - α + β₁ * β₂) :
    (x = max 0 (I + α * x - β₁ * y) ∧ y = max 0 (β₂ * x)) ↔
      x = I / (1 - α + β₁ * β₂) ∧ y = β₂ * x := by
  constructor
  · rintro ⟨hx, hy⟩
    have hx₀ : 0 ≤ x := hx ▸ le_max_left _ _
    rw [max_eq_right (mul_nonneg hβ hx₀)] at hy
    by_cases h : 0 ≤ I + α * x - β₁ * y
    · rw [max_eq_right h] at hx
      refine ⟨(eq_div_iff hd.ne').mpr ?_, hy⟩
      rw [hy] at hx
      linarith only [hx]
    · rw [max_eq_left (le_of_not_ge h)] at hx
      rw [hx, mul_zero] at hy
      simp [hx, hy, hI.le] at h
  · rintro ⟨hx, rfl⟩
    have hx₀ : 0 ≤ x := hx ▸ (div_pos hI hd).le
    have hlin : I + α * x - β₁ * (β₂ * x) = x := by
      linarith only [(eq_div_iff hd.ne').mp hx]
    rw [hlin, max_eq_right hx₀, max_eq_right (mul_nonneg hβ hx₀)]
    exact ⟨rfl, rfl⟩

private theorem projected_posDef :
    (!![49 / 64, 3 / 8; 3 / 8, 49 / 64] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [conjTranspose_apply]
  · intro z hz
    have h : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra! h
      apply hz
      funext i
      fin_cases i <;> simp [h.1, h.2]
    have hs : 0 < (z 0) ^ 2 + (z 1) ^ 2 := by
      rcases h with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    norm_num [vec2_dotProduct, mulVec]
    change 0 < z 0 * (49 / 64 * z 0 + 3 / 8 * z 1) + z 1 * (3 / 8 * z 0 + 49 / 64 * z 1)
    nlinarith only [hs, sq_nonneg (z 0 + z 1)]

/-- In the unit-leak, unit-time-constant circuit with no lateral excitation, choose
`α = 5/4`, `β₁ = 2`, `β₂ = 1/4` and constant input `(5,4,0)`. These satisfy the strict
parameter bounds. At `e = (4,8,3)` the preactivation equals `e` and all entries are positive.
The constant trajectory at `e` solves the rate equation for all real times.
For every switch mask `Σ`, the effective Jacobian `ΣW − I` has negative trace.
Yet the all-active Jacobian `J = W − I` expands the mixed direction
`(1,−1,0)` with eigenvalue `1/4`, and `V J Vᵀ` for the two excitatory input rows in Eq. (8)
is positive definite, with the identity metric. Thus projected expansion does not force
every initial state to leave this active set.

Sources: Rutishauser, Slotine and Douglas (2015), Eqs. (1), (2), (4), (6)–(8), (18),
https://doi.org/10.1371/journal.pcbi.1004039; the stationary example is derived here. -/
theorem projected_expansion_at_equilibrium :
    let W := weights (5 / 4) 2 (1 / 4)
    let b : Fin 3 → ℝ := ![5, 4, 0]
    let e : Fin 3 → ℝ := ![4, 8, 3]
    let V : Matrix (Fin 2) (Fin 3) ℝ := !![5 / 4, 0, -2; 0, 5 / 4, -2]
    let J := W - 1
    (1 < (5 / 4 : ℝ) ∧ (5 / 4 : ℝ) < 2 * Real.sqrt (2 * (1 / 4)) ∧
      (1 / 4 : ℝ) < 2 * (1 / 4) ∧ 2 * (1 / 4 : ℝ) < 1) ∧
    (W *ᵥ e + b = e ∧ ∀ i, 0 < e i) ∧
    IsIntegralCurve (fun _ => e) (fun _ => field W b) ∧
    (∀ σ : Fin 3 → Bool, (diagonal (fun i => if σ i then (1 : ℝ) else 0) * W - 1).trace < 0) ∧
    J *ᵥ ![1, -1, 0] = (1 / 4 : ℝ) • ![1, -1, 0] ∧ (V * J * Vᵀ).PosDef := by
  intro W b e V J
  have hpre : W *ᵥ e + b = e := by
    funext i
    fin_cases i <;> norm_num [W, b, e, weights, mulVec, dotProduct, Fin.sum_univ_succ]
  have hpos (i : Fin 3) : 0 < e i := by fin_cases i <;> norm_num [e]
  have he : field W b e = 0 := by
    funext i
    have hi := congrFun hpre i
    change (∑ j, W i j * e j) + b i = e i at hi
    change -e i + max 0 ((∑ j, W i j * e j) + b i) = 0
    rw [hi, max_eq_right (hpos i).le, neg_add_cancel]
  have hJ : J = !![1 / 4, 0, -2; 0, 1 / 4, -2; 1 / 4, 1 / 4, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, W, weights, Matrix.sub_apply, Matrix.one_apply]
  refine ⟨⟨by norm_num, ?_, by norm_num, by norm_num⟩, ⟨hpre, hpos⟩, ?_, ?_, ?_, ?_⟩
  · have hs : (5 / 8 : ℝ) < Real.sqrt (2 * (1 / 4)) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · intro t
    change HasDerivAt (fun _ : ℝ => e) (field W b e) t
    rw [he]
    exact hasDerivAt_const t e
  · intro σ
    cases h₀ : σ 0 <;> cases h₁ : σ 1 <;>
      norm_num [trace_fin_three, diagonal_mul, W, weights, h₀, h₁, one_apply]
  · rw [hJ]
    funext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ]
  · have hV : V * J * Vᵀ = !![49 / 64, 3 / 8; 3 / 8, 49 / 64] := by
      rw [hJ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [V, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_succ]
    rw [hV]
    exact projected_posDef

end Domains.Biology.Neuroscience.SoftWTA
