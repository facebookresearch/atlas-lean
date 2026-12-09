/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.FirstOrderChargeCurrent
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.NormNum

/-!
# Tests for first-order charge and current about a resting plasma

This module instantiates `WantedExt.Physics.first_order_charge_current` on the
concrete non-degenerate case of charge magnitude `2`, equilibrium density `3`, the
time coordinate as density perturbation, and the position as velocity perturbation,
and derives each of its conclusions as a corollary.
-/

namespace MathlibExtTest.Physics.FirstOrderChargeCurrent

open scoped ContDiff

private def n₁ : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p => p.1

private def u₁ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun p => p.2

private theorem hn₁ : ContDiff ℝ ∞ n₁ := contDiff_fst

private theorem hu₁ : ContDiff ℝ ∞ u₁ := contDiff_snd

theorem equilibrium_neutral (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    2 * 3 - 2 * (3 + 0 * n₁ p) = 0 ∧
    (-2 : ℝ) • ((3 + 0 * n₁ p) • (0 : ℝ) • u₁ p) = 0 := by
  have h := WantedExt.Physics.first_order_charge_current (2 : ℝ) (3 : ℝ) (by norm_num)
    (by norm_num) n₁ u₁ hn₁ hu₁
  dsimp only at h
  obtain ⟨hneut, -, -, -⟩ := h
  exact ⟨(hneut p).2.2.1, (hneut p).2.2.2⟩

theorem polynomial_identities (η : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    2 * 3 - 2 * (3 + η * n₁ p) = -2 * η * n₁ p ∧
    (-2 : ℝ) • ((3 + η * n₁ p) • η • u₁ p) =
      (-2 * 3 * η) • u₁ p + (-2 * η ^ 2 * n₁ p) • u₁ p := by
  have h := WantedExt.Physics.first_order_charge_current (2 : ℝ) (3 : ℝ) (by norm_num)
    (by norm_num) n₁ u₁ hn₁ hu₁
  dsimp only at h
  obtain ⟨-, hpoly, -, -⟩ := h
  exact hpoly η p

theorem first_order_coefficients (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun η => 2 * 3 - 2 * (3 + η * n₁ p)) (-2 * n₁ p) 0 ∧
    HasDerivAt (fun η => (-2 : ℝ) • ((3 + η * n₁ p) • η • u₁ p))
      ((-2 * 3 : ℝ) • u₁ p) 0 ∧
    deriv (fun η => 2 * 3 - 2 * (3 + η * n₁ p)) 0 = -2 * n₁ p ∧
    deriv (fun η => (-2 : ℝ) • ((3 + η * n₁ p) • η • u₁ p)) 0 =
      (-2 * 3 : ℝ) • u₁ p := by
  have h := WantedExt.Physics.first_order_charge_current (2 : ℝ) (3 : ℝ) (by norm_num)
    (by norm_num) n₁ u₁ hn₁ hu₁
  dsimp only at h
  obtain ⟨-, -, hderiv, -⟩ := h
  exact hderiv p

theorem linearized_continuity (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (hbal : ∀ t x, HasDerivAt
      (fun η => WantedExt.Physics.plasmaNumberBalance (fun p => 3 + η * n₁ p)
        (fun p => η • u₁ p) t x) 0 0) :
    WantedExt.Physics.plasmaTimeDerivative n₁ t x +
        3 * WantedExt.Physics.plasmaDivergence u₁ t x = 0 ∧
    WantedExt.Physics.plasmaTimeDerivative
        (fun p => deriv (fun η => 2 * 3 - 2 * (3 + η * n₁ p)) 0) t x +
      WantedExt.Physics.plasmaDivergence
        (fun p => deriv
          (fun η => (-2 : ℝ) • ((3 + η * n₁ p) • η • u₁ p)) 0) t x = 0 := by
  have h := WantedExt.Physics.first_order_charge_current (2 : ℝ) (3 : ℝ) (by norm_num)
    (by norm_num) n₁ u₁ hn₁ hu₁
  dsimp only at h
  obtain ⟨-, -, -, hcont⟩ := h
  exact (hcont hbal) t x

end MathlibExtTest.Physics.FirstOrderChargeCurrent
