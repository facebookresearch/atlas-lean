/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.CompactSublevelLaSalle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for forward invariance of compact sublevel sets and LaSalle's principle

* **Decay.** For `x' = -x` on `ℝ` with `V(x) = x²` and `c = 1`, so `K = [-1, 1]`, the theorem
  applies with `t₀ = 0`: it gives a solution from `1/2` that stays in `[-1, 1]` with `V`
  nonincreasing, and a continuous semiflow on `[-1, 1]` with `V` nonincreasing along its orbits.
* **The sign condition is needed.** For `x' = x` the orbital derivative `DV(x)[x] = 2 x²` is
  positive at `x = 1`, so the sign hypothesis fails, and the solution `e^t / 2` from `1/2` leaves
  `[-1, 1]`: `(e / 2)² > 1`.
-/

open Set Filter
open scoped NNReal

namespace MathlibExtTest.Analysis.ODE.CompactSublevelLaSalle

open MathlibExt.Analysis.ODE.CompactSublevelLaSalle

/-- The sublevel set `{x | x² ≤ 1}` is `[-1, 1]`, hence compact. -/
theorem isCompact_sublevel : IsCompact {x ∈ (univ : Set ℝ) | x ^ 2 ≤ 1} := by
  have heq : {x ∈ (univ : Set ℝ) | x ^ 2 ≤ 1} = Icc (-1) 1 := by
    ext x
    simp only [mem_univ, true_and, mem_ofPred_eq, mem_Icc]
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
    · rintro ⟨hl, hu⟩
      nlinarith
  rw [heq]
  exact isCompact_Icc

/-- The field `(t, x) ↦ -x` is locally Lipschitz in the state, with constant `1`. -/
theorem lipschitz_neg : ∀ p ∈ (univ : Set ℝ) ×ˢ (univ : Set ℝ), ∃ C : NNReal, ∃ s ∈ nhds p,
    ∀ t : ℝ, ∀ u w : ℝ, (t, u) ∈ s ∩ (univ ×ˢ univ) → (t, w) ∈ s ∩ (univ ×ˢ univ) →
      dist ((fun p : ℝ × ℝ => -p.2) (t, u)) ((fun p : ℝ × ℝ => -p.2) (t, w)) ≤ C * dist u w :=
  fun _ _ => ⟨1, univ, univ_mem, fun t u w _ _ => by
    simp only [dist_neg_neg, NNReal.coe_one, one_mul, le_refl]⟩

/-- Along `x' = -x`, `V(x) = x²` has orbital derivative `-2 x² ≤ 0`. -/
theorem orbital_deriv_nonpos : ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ (univ : Set ℝ),
    (fderiv ℝ (fun x : ℝ => x ^ 2) x) ((fun p : ℝ × ℝ => -p.2) (t, x)) ≤ 0 := by
  intro t _ x _
  rw [(hasDerivAt_pow 2 x).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, smul_eq_mul]
  nlinarith [sq_nonneg x]

/-- Part 1 for `x' = -x`: a solution from `1/2` stays in `[-1, 1]`, with `x²` nonincreasing. -/
example : ∃ x : ℝ → ℝ, x 0 = 1 / 2 ∧ (∀ t ∈ Ici (0 : ℝ), HasDerivAt x (-x t) t) ∧
    AntitoneOn (fun t => x t ^ 2) (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), x t ^ 2 ≤ 1 := by
  have h := compact_sublevel_forward_invariance_lasalle (E := ℝ) isOpen_univ (fun p => -p.2)
    (by fun_prop) lipschitz_neg (fun x => x ^ 2) (by fun_prop) 1 _ rfl isCompact_sublevel 0
    orbital_deriv_nonpos
  obtain ⟨x, hx0, hx, hV, hK⟩ := h.1 (1 / 2) ⟨mem_univ _, by norm_num⟩
  exact ⟨x, hx0, fun t ht => (hx t ht).2, hV, fun t ht => (hK t ht).2⟩

/-- Part 2 for `x' = -x`: a continuous semiflow on `[-1, 1]`, along whose orbits `x²` does not
increase. -/
example : ∃ ϕ : Flow ℝ≥0 ↥{x ∈ (univ : Set ℝ) | x ^ 2 ≤ 1},
    ∀ x₀, Antitone fun t : ℝ≥0 => (ϕ t x₀ : ℝ) ^ 2 := by
  have h := compact_sublevel_forward_invariance_lasalle (E := ℝ) isOpen_univ (fun p => -p.2)
    (by fun_prop) lipschitz_neg (fun x => x ^ 2) (by fun_prop) 1 _ rfl isCompact_sublevel 0
    orbital_deriv_nonpos
  obtain ⟨ϕ, -, hanti, -⟩ := h.2 (fun x => -x) (fun _ _ => rfl) 1
    (LipschitzWith.neg (LipschitzWith.id)).lipschitzOnWith rfl
  exact ⟨ϕ, hanti⟩

/-- For `x' = x` the sign hypothesis fails: the orbital derivative `DV(x)[x] = 2 x²` is `2 > 0`
at `x = 1`. The solution `e^t / 2` of `x' = x` from `1/2` leaves the sublevel set `[-1, 1]` by
time `1`. -/
example : ¬ (∀ t ∈ Ici (0 : ℝ), ∀ x ∈ (univ : Set ℝ),
      (fderiv ℝ (fun x : ℝ => x ^ 2) x) ((fun p : ℝ × ℝ => p.2) (t, x)) ≤ 0) ∧
    (∀ t, HasDerivAt (fun t => Real.exp t / 2) (Real.exp t / 2) t) ∧
    Real.exp 0 / 2 = 1 / 2 ∧ 1 < (Real.exp 1 / 2) ^ 2 := by
  refine ⟨fun h => ?_, fun t => (Real.hasDerivAt_exp t).div_const 2, by norm_num, ?_⟩
  · have h1 := h 0 le_rfl 1 (mem_univ _)
    rw [(hasDerivAt_pow 2 (1 : ℝ)).hasFDerivAt.fderiv] at h1
    norm_num at h1
  · have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    nlinarith

end MathlibExtTest.Analysis.ODE.CompactSublevelLaSalle
