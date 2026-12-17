/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.GouyChapmanProfile
import Mathlib.Tactic.NormNum

/-!
# Tests for the Gouy–Chapman profile

The profile with `g = 0` vanishes; the zero potential is a decaying solution, so the
prescribed-charge theorem at charge `0` forces every decaying solution with zero boundary slope to
vanish on `[0, ∞)`, and the prescribed-potential theorem at potential `0` forces every decaying
solution with `Φ(0) = 0` to vanish there. At charge `h = 3` the parameter is
`g = 3 / (2 + √13)`, and the profile for a surface potential `Φ₀` takes the value `Φ₀` at `0`.
-/

open Set Filter Topology
open WantedExt.Biology.Biophysics.GouyChapmanWanted

namespace DomainsTest.Biology.Biophysics.GouyChapmanProfile

example (X : ℝ) : gcProfile 0 X = 0 := by
  simp [gcProfile]

example : IsDecayingPBSolution (fun _ => 0) (fun _ => 0) :=
  ⟨fun X _ => ⟨hasDerivWithinAt_const X _ 0, by simpa using hasDerivWithinAt_const X _ 0⟩,
    tendsto_const_nhds⟩

/-- At zero charge, every decaying solution with zero boundary slope vanishes on `[0, ∞)`. -/
example (Φ Φ' : ℝ → ℝ) (hΦ : IsDecayingPBSolution Φ Φ') (h0 : Φ' 0 = 0) (X : ℝ)
    (hX : 0 ≤ X) : Φ X = 0 := by
  have h := (existsUnique_charge 0).2 Φ Φ' hΦ (by simp [h0]) X hX
  simpa [gcProfile] using h

/-- At surface potential `0`, every decaying solution with `Φ(0) = 0` vanishes on `[0, ∞)`. -/
example (Φ Φ' : ℝ → ℝ) (hΦ : IsDecayingPBSolution Φ Φ') (h0 : Φ 0 = 0) (X : ℝ)
    (hX : 0 ≤ X) : Φ X = 0 := by
  have h := (existsUnique_potential 0).2.2 Φ Φ' hΦ h0 X hX
  simpa [gcProfile] using h

/-- The profile for the surface potential `Φ₀` takes the value `Φ₀` at the surface. -/
example (Φ₀ : ℝ) : gcProfile (Real.tanh (Φ₀ / 4)) 0 = Φ₀ :=
  (existsUnique_potential Φ₀).2.1

/-- At charge `3` the profile parameter is `3 / (2 + √13)`. -/
example : ∃ Φ' : ℝ → ℝ, IsDecayingPBSolution (gcProfile (3 / (2 + Real.sqrt 13))) Φ' ∧
    -Φ' 0 = 3 := by
  have h := (existsUnique_charge 3).1
  norm_num at h
  exact h

end DomainsTest.Biology.Biophysics.GouyChapmanProfile
