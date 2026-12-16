/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open scoped BigOperators ContDiff Manifold Topology

namespace MathlibExt.Combinatorics

/-- **Quadratic cone point of a hypersurface.** For `d ≥ 2` and a subset `V ⊆ ℂᵈ`,
in particular a complex hypersurface, the quadratic cone point predicate is `P` such that
`P w` holds exactly when `w ∈ V` and there is a smooth ambient real local diffeomorphism
`φ` at `w` with `φ w = 0` and, on a neighbourhood of `w`,
`z ∈ V ↔ ∑ i, (φ z i)^2 = 0`. Smooth means `C∞` over `ℝ`, including the local inverse.
This identifies subset germs with the zero-set germ of `z₁² + ⋯ + z_d²`, rather than
identifying defining functions. The defining conditions use only the underlying subset `V`.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, §7.4, Cone points,
printed p. 227, https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
public def_wanted quadraticConePoint (d : ℕ) (hd : 2 ≤ d) (V : Set (Fin d → ℂ)) :
    {P : (Fin d → ℂ) → Prop // ∀ w : Fin d → ℂ,
      P w ↔ w ∈ V ∧ ∃ φ : (Fin d → ℂ) → (Fin d → ℂ),
        IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ φ w ∧
        φ w = 0 ∧ ∀ᶠ z in 𝓝 w, (z ∈ V ↔ ∑ i : Fin d, (φ z i)^2 = 0)}

end MathlibExt.Combinatorics
