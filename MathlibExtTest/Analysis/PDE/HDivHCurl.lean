/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.HDivHCurl

/-!
Tests for `H(div; Ω)` and `H(curl; Ω)`: the cyclic index pattern of `curl`, the zero curl of a
constant field, the zero field in both spaces on every set, and the zero norms of the zero field.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.PDE.HDivHCurl

open MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev (isWeakDivergenceOn_zero)
open MathlibExt.Analysis.PDE.HDivHCurl

/-! ### The components of `curl` -/

example (φ : Fin 3 → E 3 → ℝ) :
    curl φ 0 = fun x => partialDeriv 1 (φ 2) x - partialDeriv 2 (φ 1) x := rfl

example (φ : Fin 3 → E 3 → ℝ) :
    curl φ 1 = fun x => partialDeriv 2 (φ 0) x - partialDeriv 0 (φ 2) x := rfl

example (φ : Fin 3 → E 3 → ℝ) :
    curl φ 2 = fun x => partialDeriv 0 (φ 1) x - partialDeriv 1 (φ 0) x := rfl

-- A constant vector field has zero curl.
example (c : Fin 3 → ℝ) : curl (fun i _ => c i) = 0 := by
  funext i x
  simp [curl, partialDeriv]

/-! ### The zero field -/

example {d : ℕ} (Ω : Set (E d)) : MemHDivOn Ω 0 :=
  ⟨fun _ => MemLp.zero, 0, MemLp.zero, isWeakDivergenceOn_zero Ω⟩

example (Ω : Set (E 3)) : IsWeakCurlOn Ω 0 0 := fun φ _ => by simp

example (Ω : Set (E 3)) : MemHCurlOn Ω 0 :=
  ⟨fun _ => MemLp.zero, 0, fun _ => MemLp.zero, fun φ _ => by simp⟩

example {d : ℕ} (Ω : Set (E d)) : hDivNorm Ω 0 0 = 0 := by
  simp [hDivNorm]

example (Ω : Set (E 3)) : hCurlNorm Ω 0 0 = 0 := by
  simp [hCurlNorm]

end MathlibExtTest.Analysis.PDE.HDivHCurl
