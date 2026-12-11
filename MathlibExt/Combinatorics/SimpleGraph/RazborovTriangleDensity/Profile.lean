/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity.Basic

/-!
# The extremal weighted complete graphs

The weight vector `profile s u v = (u, …, u, v)` on `Fin (s + 1)`, with `s` entries `u` and last
entry `v`. With `0 < v ≤ u` and `s u + v = 1`, the weighted complete graph with these weights is
the complete `(s + 1)`-partite graphon whose `s` largest parts have size `u`, and its triangle
density is Razborov's function `h` of its edge density (`triangleDensity_profile_eq`). Every edge
density in `[0, 1)` is attained by such a profile (`exists_profile`).

We also record that `h` is nonnegative and continuous from the left on `[0, 1)`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

/-- **The extremal weights** `(u, …, u, v)` on `Fin (s + 1)`: `s` entries `u`, last entry `v`. -/
noncomputable def profile (s : ℕ) (u v : ℝ) : Fin (s + 1) → ℝ :=
  fun i => if i = Fin.last s then v else u

theorem isProbVec_profile {s : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsum : (s : ℝ) * u + v = 1) : IsProbVec (profile s u v) := by
  sorry

/-- The weighted complete graph with weights `(u, …, u, v)`, `0 < v ≤ u`, attains Razborov's
bound. -/
theorem triangleDensity_profile_eq {s : ℕ} {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u)
    (hsum : (s : ℝ) * u + v = 1) :
    triangleDensity completeGraph (profile s u v) =
      razborovTriangleDensity (edgeDensity completeGraph (profile s u v)) := by
  sorry

/-- Every edge density in `[0, 1)` is the edge density of a weighted complete graph with weights
`(u, …, u, v)`, `0 < v ≤ u`. -/
theorem exists_profile {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    ∃ (s : ℕ) (u v : ℝ), 0 < v ∧ v ≤ u ∧ (s : ℝ) * u + v = 1 ∧
      edgeDensity completeGraph (profile s u v) = e := by
  sorry

theorem razborovTriangleDensity_nonneg (a : ℝ) : 0 ≤ razborovTriangleDensity a := by
  sorry

/-- Razborov's function is continuous from the left on `[0, 1)`. -/
theorem razborovTriangleDensity_left_continuous {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ b, a - δ < b → b ≤ a →
      razborovTriangleDensity a - ε < razborovTriangleDensity b := by
  sorry

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
