/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.OffsetComponents.Boundary
import MathlibExt.Topology.MetricSpace.OffsetComponents.Connected
import MathlibExt.Topology.MetricSpace.OffsetComponents.Endpoints
import Counterexamples.TopologistsSineCurve
import Mathlib.Tactic

/-!
# Open versus closed thresholds, and compact versus arbitrary centers
-/

noncomputable section
open Set Metric Relation MathlibExt.Topology.TDA Topology.OffsetComponents
namespace OffsetComponentTest

example : ¬ JoinedIn (thickening 1 ({0, 2} : Set ℝ)) 0 2 := by
  rw [(two_centers (0 : ℝ) 2 zero_lt_one).1]; norm_num [Real.dist_eq]
example : JoinedIn (cthickening 1 ({0, 2} : Set ℝ)) 0 2 := by
  rw [(two_centers (0 : ℝ) 2 zero_lt_one).2]; norm_num [Real.dist_eq]
example : JoinedIn (thickening (3 / 2) ({0, 2} : Set ℝ)) 0 2 := by
  rw [(two_centers (0 : ℝ) 2 (by norm_num : 0 < (3 / 2 : ℝ))).1]; norm_num [Real.dist_eq]
example : ¬ JoinedIn (cthickening (1 / 2) ({0, 2} : Set ℝ)) 0 2 := by
  rw [(two_centers (0 : ℝ) 2 (by norm_num : 0 < (1 / 2 : ℝ))).2]; norm_num [Real.dist_eq]

-- The theorem applies even to a non-path-connected center set.
example (r : ℝ) (hr : 0 < r) : ¬ IsPathConnected TopologistsSineCurve.T ∧
    IsPathConnected (thickening r TopologistsSineCurve.T) :=
  ⟨TopologistsSineCurve.not_isPathConnected_T,
    connected_neighborhood TopologistsSineCurve.isConnected_T hr⟩
example (r : ℝ) (hr : 0 < r) (x y : ℝ) : ¬ JoinedIn (thickening r (∅ : Set ℝ)) x y := by
  rw [open_endpoints hr]; simp
example {r : ℝ} (hr : 0 < r) (x y : ℝ) : ¬ JoinedIn (cthickening r (∅ : Set ℝ)) x y := by
  rw [closed_endpoints isCompact_empty hr]; simp
example (a b : Icc (0 : ℝ) 1) : slDist dist a b = 0 := by
  apply zero_of_component; simp
example : ¬ SLEquiv dist 0 (⟨0, by simp⟩ : Icc (0 : ℝ) 1) (⟨1, by simp⟩ : Icc (0 : ℝ) 1) := by
  intro h
  have e := EqvGen.eqvGen_le (r' := Eq)
    (fun _ _ e => dist_eq_zero.mp (e.antisymm dist_nonneg)) _ _ h
  exact zero_ne_one (congrArg Subtype.val e)
example (s : Finset ℝ) (x y : (s : Set ℝ)) {r : ℝ} (hr : 0 < r) :
    JoinedIn (cthickening r (s : Set ℝ)) x.val y.val ↔ (ripsGraph (2 * r)).Reachable x y := by
  rw [closed_join s.finite_toSet.isCompact hr, ← slEquiv_iff_slDist_le (by positivity : 0 ≤ 2 * r),
    slEquiv_dist_iff_reachable]
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) (a b : s)
    (r : ℝ) (hr : 0 < r) (h : IsCompact s) (v : slDist dist a b = 2 * r) :
    ¬ JoinedIn (thickening r s) a.val b.val ∧ JoinedIn (cthickening r s) a.val b.val := by
  rw [open_join hr, closed_join h hr, v]; simp
example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) (a : s)
    (r : ℝ) (hr : 0 < r) (p : E) (d : dist p a.val < r) :
    connectedComponentIn (thickening r s) p = pathComponentIn (thickening r s) p :=
  (open_at hr a d).1.trans (((open_component hr a).1.trans (open_component hr a).2.symm).trans
    (open_at hr a d).2.symm)
example : cthickening 1 (Iio (0 : ℝ) ∪ Ioi 2) = univ := missing_endpoints.1
example (p : ℝ) : ¬ JoinedIn (thickening (0 : ℝ) {p}) p p := by
  intro h; simpa [thickening_singleton] using h.source_mem

end OffsetComponentTest
