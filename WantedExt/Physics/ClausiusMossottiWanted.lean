/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The Clausius–Mossotti relation -/

open Asymptotics Filter Topology

namespace WantedExt.Physics

/-- Let `ε₀ > 0` be the vacuum permittivity, `N > 0` the number of molecules per unit volume, and
`α` the molecular polarizability in the convention `p = α ε₀ E_local`, so that `α` has the
dimension of a volume. Let the (scalar) polarization `P` and macroscopic field `E ≠ 0` satisfy the
Lorentz local-field relation `P = N α ε₀ (E + P / (3 ε₀))` and the constitutive relation
`P = (κ - 1) ε₀ E` of the dielectric constant `κ`.

* If `N α ≠ 3`, then `κ - 1 = N α / (1 - N α / 3)`, equivalently `(κ - 1) / (κ + 2) = N α / 3`.
* If `N α = 3`, no pair `(P, E)` with `E ≠ 0` satisfies the local-field relation.
* In the dilute limit, `x / (1 - x / 3) = x + O(x ^ 2)` as `x = N α → 0`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 11-4, Eqs. (11.24)–(11.25), and Section 11-5,
Eqs. (11.26)–(11.29). -/
public theorem_wanted clausius_mossotti :
    (∀ {N α ε₀ P E κ : ℝ}, 0 < N → 0 < ε₀ → E ≠ 0 → P = N * α * ε₀ * (E + P / (3 * ε₀)) →
      P = (κ - 1) * ε₀ * E → N * α ≠ 3 →
        κ - 1 = N * α / (1 - N * α / 3) ∧ (κ - 1) / (κ + 2) = N * α / 3) ∧
    (∀ {N α ε₀ : ℝ}, 0 < N → 0 < ε₀ → N * α = 3 →
      ¬ ∃ P E : ℝ, E ≠ 0 ∧ P = N * α * ε₀ * (E + P / (3 * ε₀))) ∧
    (fun x : ℝ => x / (1 - x / 3) - x) =O[𝓝 0] fun x : ℝ => x ^ 2

end WantedExt.Physics
