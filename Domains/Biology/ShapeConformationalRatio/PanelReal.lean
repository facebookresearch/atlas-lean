/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Quad

/-! # Real-analytic facts about one panel -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore

theorem uf_eq_tf (y : ℝ) : uf y = sg0 / xi0 * tf y - (sg0 / xi0 - mu0) := by
  rw [uf_eq]; ring

theorem rpow_neg_sub_one {c : ℝ} (hc : 0 < c) : c ^ (-xi0 - 1) = tf c / c := by
  unfold tf
  rw [Real.rpow_sub hc, Real.rpow_one]

theorem Gc_uf {y : ℝ} (hy : 0 < y) : Gc (uf y) = Real.exp (-y) := by
  unfold Gc gcdf
  have h1 : xi0 / sg0 * uf y + (1 - xi0 * mu0 / sg0) = tf y := by
    rw [uf_eq_tf]; field_simp; ring
  rw [h1, ite_eq_left (tf_pos hy)]
  congr 2
  unfold tf
  rw [← Real.rpow_mul hy.le]
  have : -xi0 * -(1 / xi0) = 1 := by field_simp
  rw [this, Real.rpow_one]

/- Range of `gg` on the `W`-interval of a panel. -/
theorem gg_range {yb ya v : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) (hv1 : uf ya ≤ v)
    (hv2 : v ≤ uf yb) :
    yb * Real.exp (-ya) / (sg0 * tf yb) ≤ gg v ∧ gg v ≤ ya * Real.exp (-yb) / (sg0 * tf ya) := by
  obtain ⟨y, hy, rfl⟩ := exists_y_of_mem hyb hba hv1 hv2
  exact gg_uf_bounds hyb hy.1 hy.2

end Domains.Biology.ShapeConformationalRatio.Half
