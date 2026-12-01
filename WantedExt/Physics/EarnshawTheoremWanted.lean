/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Earnshaw's theorem -/

open Filter Topology InnerProductSpace

namespace WantedExt.Physics

/-- Let `U ⊆ ℝ³` be open, with the Euclidean structure, and let `φ` be harmonic on `U`
(`HarmonicOnNhd φ U`: `φ` is `C²` and `Δ φ = 0` near each point of `U`), which is the
electrostatic potential where the charge density vanishes: `E = -∇φ` and `∇ ⬝ E = ρ / ε₀ = 0`.
Then no point `x₀ ∈ U` is a strict local minimum of `φ`, and none is a strict local maximum,
where `x₀` is a strict local minimum when `φ x₀ < φ x` for all `x ≠ x₀` near `x₀`. Consequently,
for every charge `q ≠ 0` the potential energy `q * φ` of a test charge has no strict local minimum
in `U`.

Strictness matters: a constant potential has every point as a non-strict minimum. The statement
says nothing at a point carrying charge, where `φ` is not harmonic.

Source: Earnshaw's theorem of electrostatics, as in R. P. Feynman, R. B. Leighton and M. Sands,
*The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Section 5-2. -/
public theorem_wanted earnshaw_theorem (U : Set (EuclideanSpace ℝ (Fin 3))) (hU : IsOpen U)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφ : HarmonicOnNhd φ U) :
    (∀ x₀ ∈ U, ¬ ∀ᶠ x in 𝓝[≠] x₀, φ x₀ < φ x) ∧ (∀ x₀ ∈ U, ¬ ∀ᶠ x in 𝓝[≠] x₀, φ x < φ x₀) ∧
    ∀ q : ℝ, q ≠ 0 → ∀ x₀ ∈ U, ¬ ∀ᶠ x in 𝓝[≠] x₀, q * φ x₀ < q * φ x

end WantedExt.Physics
