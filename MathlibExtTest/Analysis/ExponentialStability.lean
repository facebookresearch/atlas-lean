/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ExponentialStability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for exponential stability of linear differential equations

The scalar matrices `-1` and `1` on a two-dimensional space exercise the stability
and instability directions. The sup norm and the sum of the sup norm with the absolute
value of the first coordinate exercise norm independence.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
second edition, Springer, 1998, Appendix C.5, Proposition C.5.1, part 1, and Definition C.5.2,
pp. 491–492.
-/

open Filter
open scoped Matrix Topology

namespace MathlibExtTest.Analysis.ExponentialStability

private noncomputable def supNorm : Seminorm ℝ (Fin 2 → ℝ) := normSeminorm ℝ (Fin 2 → ℝ)

private noncomputable def otherNorm : Seminorm ℝ (Fin 2 → ℝ) :=
  supNorm + (normSeminorm ℝ ℝ).comp (LinearMap.proj 0)

private theorem supNorm_kernel (v : Fin 2 → ℝ) (h : supNorm v = 0) : v = 0 :=
  norm_eq_zero.mp h

private theorem otherNorm_kernel (v : Fin 2 → ℝ) (h : otherNorm v = 0) : v = 0 := by
  apply supNorm_kernel v
  have hp := apply_nonneg supNorm v
  have hq := norm_nonneg (v 0)
  change supNorm v + ‖v 0‖ = 0 at h
  linarith

example : supNorm (fun _ => 1) = 1 ∧ otherNorm (fun _ => 1) = 2 := by
  change ‖fun _ : Fin 2 => (1 : ℝ)‖ = 1 ∧
    ‖fun _ : Fin 2 => (1 : ℝ)‖ + ‖(1 : ℝ)‖ = 2
  norm_num

private noncomputable def stable : Matrix (Fin 2) (Fin 2) ℝ := (-1 : ℝ) • 1

private theorem stable_hurwitz : stable.IsHurwitz :=
  Matrix.isHurwitz_smul_one (by norm_num)

private theorem stable_decay :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin 2 → ℝ,
      supNorm (NormedSpace.exp (t • stable) *ᵥ v) ≤
        M * Real.exp (-(c * t)) * supNorm v :=
  (MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    stable supNorm supNorm_kernel).1.mp stable_hurwitz

example : stable.IsHurwitz :=
  (MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    stable supNorm supNorm_kernel).1.mpr stable_decay

private theorem stable_convergence : ∀ ξ : ℝ → Fin 2 → ℝ,
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt ξ (stable *ᵥ ξ t) (Set.Ici 0) t) →
      Tendsto ξ atTop (𝓝 0) :=
  (MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    stable supNorm supNorm_kernel).2.1.mp stable_decay

example : ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin 2 → ℝ,
    supNorm (NormedSpace.exp (t • stable) *ᵥ v) ≤
      M * Real.exp (-(c * t)) * supNorm v :=
  (MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    stable supNorm supNorm_kernel).2.1.mpr stable_convergence

private theorem stable_decay_other :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin 2 → ℝ,
      otherNorm (NormedSpace.exp (t • stable) *ᵥ v) ≤
        M * Real.exp (-(c * t)) * otherNorm v :=
  ((MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    stable supNorm supNorm_kernel).2.2 otherNorm otherNorm_kernel).mp stable_decay

example : ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin 2 → ℝ,
    supNorm (NormedSpace.exp (t • stable) *ᵥ v) ≤
      M * Real.exp (-(c * t)) * supNorm v :=
  ((MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    stable supNorm supNorm_kernel).2.2 otherNorm otherNorm_kernel).mpr stable_decay_other

example : Tendsto (fun t : ℝ => Real.exp (-t) • (fun _ : Fin 2 => (1 : ℝ))) atTop (𝓝 0) := by
  apply stable_convergence
  intro t _
  have h := ((hasDerivAt_id t).neg.exp).smul_const (fun _ : Fin 2 => (1 : ℝ))
  simpa [stable, Matrix.smul_mulVec, Matrix.neg_mulVec, smul_smul, mul_comm] using h.hasDerivWithinAt

private theorem growing_solution (t : ℝ) :
    HasDerivWithinAt (fun t : ℝ => Real.exp t • (fun _ : Fin 2 => (1 : ℝ)))
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Real.exp t • (fun _ : Fin 2 => (1 : ℝ))))
      (Set.Ici 0) t := by
  simpa using ((Real.hasDerivAt_exp t).smul_const
    (fun _ : Fin 2 => (1 : ℝ))).hasDerivWithinAt

private theorem growing_not_convergent :
    ¬Tendsto (fun t : ℝ => Real.exp t • (fun _ : Fin 2 => (1 : ℝ))) atTop (𝓝 0) := by
  intro h
  have hc : Tendsto Real.exp atTop (𝓝 0) := by
    simpa using tendsto_pi_nhds.mp h (0 : Fin 2)
  have hge : ∀ᶠ t : ℝ in atTop, 1 ≤ Real.exp t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact Real.one_le_exp_iff.mpr ht
  have := ge_of_tendsto hc hge
  norm_num at this

example : ¬(∀ ξ : ℝ → Fin 2 → ℝ,
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt ξ
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ t) (Set.Ici 0) t) → Tendsto ξ atTop (𝓝 0)) := by
  intro h
  exact growing_not_convergent (h _ (fun t _ => growing_solution t))

example : ¬(∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin 2 → ℝ,
    supNorm (NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) ≤
      M * Real.exp (-(c * t)) * supNorm v) := by
  intro h
  have hs := (MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    (1 : Matrix (Fin 2) (Fin 2) ℝ) supNorm supNorm_kernel).2.1.mp h
  exact growing_not_convergent (hs _ (fun t _ => growing_solution t))

example : ¬(1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  intro h
  have hd := (MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    (1 : Matrix (Fin 2) (Fin 2) ℝ) supNorm supNorm_kernel).1.mp h
  have hs := (MathlibExt.Analysis.ExponentialStabilityWanted.isHurwitz_iff_exponential_stability
    (1 : Matrix (Fin 2) (Fin 2) ℝ) supNorm supNorm_kernel).2.1.mp hd
  exact growing_not_convergent (hs _ (fun t _ => growing_solution t))

end MathlibExtTest.Analysis.ExponentialStability
