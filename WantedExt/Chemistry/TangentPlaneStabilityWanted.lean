/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.SupportingGradient
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition

/-! # The tangent-plane test for stability against phase splitting -/

open Chemistry.Amounts MathlibExt.SupportingGradient

namespace WantedExt.Chemistry

/-- At fixed temperature and pressure, let `g` be the finite, real-valued molar Gibbs energy
of one phase model, neglecting interfacial energy. The closed composition simplex `S` includes
boundary compositions. Strictly positive component amounts `n` give a relative-interior feed
`z = moleFraction n`; every relative-interior composition is represented by taking `n = z`.

The hypothesis `hdiff` requires differentiability only within the affine hull `∑ i, w i = 1`.
The ambient functional `L` represents its derivative on zero-sum directions; its values on
other directions are immaterial. Such a representative exists in finite dimensions.

The tangent-plane distance is `D_z(w) = g w - g z - L (w - z)`. Nonnegativity at every `w ∈ S`,
expressed by `IsSupportingGradient`, is equivalent to every finite material-balanced split
having energy at least `g z`. Fractions may be zero. No convexity of `g` is assumed; equality
permits coexistence. All phases use the same model `g`.

Sources: M. L. Michelsen, *The isothermal flash problem. Part I. Stability*,
Fluid Phase Equilibria 9 (1982), 1–19; J. Gernert, A. Jäger and R. Span,
*Calculation of phase equilibria for multi-component mixtures using highly accurate Helmholtz
energy equations of state*, Fluid Phase Equilibria 375 (2014), 209–218, §3.1.3. -/
public theorem_wanted tangent_plane_stability {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : (ι → ℝ) → ℝ) (n : ι → ℝ) (hn : ∀ i, 0 < n i)
    (L : (ι → ℝ) →L[ℝ] ℝ)
    (hdiff : HasFDerivWithinAt g L {w : ι → ℝ | ∑ i, w i = 1} (moleFraction n)) :
    let z := moleFraction n
    let S : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
    IsSupportingGradient g S z L ↔
      ∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → ι → ℝ),
        (∀ j, 0 ≤ lam j) → (∀ j, w j ∈ S) →
        (∑ j, lam j = 1) → (∑ j, lam j • w j = z) →
        g z ≤ ∑ j, lam j * g (w j)

end WantedExt.Chemistry
