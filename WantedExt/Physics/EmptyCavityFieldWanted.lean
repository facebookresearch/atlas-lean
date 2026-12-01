/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The electric field vanishes in an empty cavity of a conductor -/

open Set InnerProductSpace

namespace WantedExt.Physics

/-- Let `U ⊆ ℝ³`, with the Euclidean structure, be a nonempty bounded open set (the cavity), and let
`φ` be continuous on the closure of `U` and harmonic on `U` (`HarmonicOnNhd φ U`, so there is no
charge in the cavity). If `φ = V` is constant on the boundary `frontier U` (the inner surface of a
conductor in electrostatic equilibrium is an equipotential), then `φ = V` on the whole closure of
`U`, and the field `E = -∇φ`, with `∇φ = gradient φ`, vanishes on `U`.

No connectedness of `U` and no regularity of its boundary is needed; the conductor's outer surface
and any external charges enter only through the constant `V`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 5-10. -/
public theorem_wanted electricField_vanishes_in_emptyCavity (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U) (hne : U.Nonempty) (hb : Bornology.IsBounded U)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hc : ContinuousOn φ (closure U))
    (hφ : HarmonicOnNhd φ U) (V : ℝ) (hV : ∀ x ∈ frontier U, φ x = V) :
    (∀ x ∈ closure U, φ x = V) ∧ ∀ x ∈ U, -gradient φ x = 0

end WantedExt.Physics
