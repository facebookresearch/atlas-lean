/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.Planar

/-!
# The parafermionic observable in a parallelogram

At the critical activity `x_c = (2 cos (π/8))⁻¹` and spin `σ = 5/8`, the Duminil-Copin-Smirnov
vertex relation, summed over the parallelogram `InPara T L`, leaves only boundary terms. Its
real part reads `1 = cos (3π/8) A + B + cos (π/8) E_L + cos (π/4) E_R`, where each term sums
`x_c ^ (number of vertices)` over the walks from the origin ending next to one side: the bottom
(away from the origin), the top, the left and the right.
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

theorem finite_paraWalk (T L : ℕ) : {l | ParaWalk T L l}.Finite := by
  sorry

/-- The critical weight of the walks in the parallelogram with property `P`. -/
noncomputable def paraSum (T L : ℕ) (P : List HoneycombVertex → Prop) : ℝ :=
  ∑' l : {l // ParaWalk T L l ∧ P l}, criticalActivity ^ l.1.length

/-- Walks ending at a bottom vertex other than the origin. -/
noncomputable def paraA (T L : ℕ) : ℝ :=
  paraSum T L fun l ↦ ∃ i : ℤ, i ≠ 0 ∧ l.getLast? = some ⟨i, 0, false⟩

/-- Walks ending at a top vertex. -/
noncomputable def paraB (T L : ℕ) : ℝ :=
  paraSum T L fun l ↦ ∃ i : ℤ, l.getLast? = some ⟨i, (T : ℤ) - 1, true⟩

/-- Walks ending at a left-side vertex. -/
noncomputable def paraEL (T L : ℕ) : ℝ :=
  paraSum T L fun l ↦ ∃ j : ℤ, l.getLast? = some ⟨-(L : ℤ), j, false⟩

/-- Walks ending at a right-side vertex. -/
noncomputable def paraER (T L : ℕ) : ℝ :=
  paraSum T L fun l ↦ ∃ j : ℤ, l.getLast? = some ⟨(L : ℤ), j, true⟩

/-- **Boundary identity** (Duminil-Copin and Smirnov, Lemma 2, in a parallelogram). -/
theorem boundary_identity {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
    Real.cos (3 * Real.pi / 8) * paraA T L + paraB T L +
      Real.cos (Real.pi / 8) * paraEL T L + Real.cos (Real.pi / 4) * paraER T L = 1 := by
  sorry

end Combinatorics.HoneycombSAW
