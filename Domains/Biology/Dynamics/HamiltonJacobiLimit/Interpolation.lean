/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Model

/-!
# Periodic linear interpolation

Draft. Bounds for `interpolate`: it is a convex combination of two vertex values, so it is
bounded by the largest absolute vertex value and is `1`-Lipschitz in the vertex values for the
maximum norm.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set

namespace Interpolation

variable {m : ℕ+}

/-- The interpolation weight at a point lies in `[0, 1)`. -/
theorem weight_mem {r : ℝ} (hr : 0 ≤ r) : 0 ≤ r - Nat.floor r ∧ r - Nat.floor r < 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hr), by linarith [Nat.lt_floor_add_one r]⟩

theorem convex_bound {s a c M : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : |a| ≤ M) (hc : |c| ≤ M) :
    |(1 - s) * a + s * c| ≤ M := by
  rw [abs_le] at ha hc ⊢
  constructor <;> nlinarith

theorem rep_nonneg (x : Trait) : 0 ≤ ((AddCircle.equivIco (1 : ℝ) 0) x).val * (m : ℝ) :=
  mul_nonneg ((AddCircle.equivIco (1 : ℝ) 0) x).2.1 (Nat.cast_nonneg _)

/-- **The interpolation is bounded by the vertex values.** -/
theorem abs_interpolate_le (v : Fin (m : ℕ) → ℝ) {M : ℝ} (hv : ∀ i, |v i| ≤ M) (x : Trait) :
    |interpolate m v x| ≤ M := by
  have hw := weight_mem (rep_nonneg (m := m) x)
  unfold interpolate
  dsimp only
  exact convex_bound hw.1 hw.2.le (hv _) (hv _)

/-- **The interpolation is linear in the vertex values.** -/
theorem interpolate_sub (v w : Fin (m : ℕ) → ℝ) (x : Trait) :
    interpolate m v x - interpolate m w x = interpolate m (v - w) x := by
  simp only [interpolate, Pi.sub_apply]
  ring

/-- **The interpolation is `1`-Lipschitz in the vertex values.** -/
theorem abs_interpolate_sub_le (v w : Fin (m : ℕ) → ℝ) {M : ℝ} (hvw : ∀ i, |v i - w i| ≤ M)
    (x : Trait) : |interpolate m v x - interpolate m w x| ≤ M := by
  rw [interpolate_sub]
  exact abs_interpolate_le _ (fun i => by simpa using hvw i) x

end Interpolation

end WantedExt.Biology.HamiltonJacobiLimitWanted
