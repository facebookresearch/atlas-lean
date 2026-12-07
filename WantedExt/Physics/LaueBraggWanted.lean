/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.CondensedMatter.Crystallography.MillerIndices
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # Equivalence of the Laue condition and Bragg's law -/

namespace WantedExt.Physics

open Real InnerProductGeometry

/-- For nontrivial elastic scattering in a Bravais lattice, with wavelength `lam > 0`, wavevector
norms `2π / lam`, and scattering angle `2θ ∈ (0, π]`, the Laue condition is equivalent to Bragg's
law for a primitive Miller index and a positive integer reflection order. Reciprocal vectors use
the crystallographic convention without `2π`; the Laue condition includes this factor, as in
`Crystallography.BravaisLattice.reciprocalVector_eq_phys_smul`. Primitivity means that the gcd of
the three integer components is one, and the reciprocal normal has the orientation of `k' - k`.

For any matching Laue index `h` and Bragg witnesses `h₀, n`, one has `h = n • h₀`. The normal
`G_h₀` bisects the angle between `-k` and `k'`, with both angles equal to `π / 2 - θ`. Reflection
across its orthogonal plane sends `k` to `k'`. The spacing of `n • h₀` is `d_h₀ / n`; the same
scattering is first order for this unreduced index. Backscattering is included. These are
geometric statements and do not determine diffraction intensities.

Sources: W. H. Bragg and W. L. Bragg, *The reflection of X-rays by crystals*, Proceedings of the
Royal Society of London A 88(605), 428–438 (1913), https://doi.org/10.1098/rspa.1913.0040;
TU Delft, *Open Solid State Notes*, “X-ray diffraction”, “The Laue condition” and the derivation
of Bragg's law, https://solidstate.quantumtinkerer.tudelft.nl/10_xray/. -/
public theorem_wanted laue_iff_bragg (Λ : Crystallography.BravaisLattice) {lam θ : ℝ}
    (hlam : 0 < lam) (k k' : EuclideanSpace ℝ (Fin 3))
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam) (hne : k' ≠ k)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ) :
    let laue : (Fin 3 → ℤ) → Prop := fun h =>
      h ≠ 0 ∧ k' - k = (2 * π) • Λ.reciprocalVector h
    let bragg : (Fin 3 → ℤ) → ℤ → Prop := fun h₀ n =>
      Finset.univ.gcd h₀ = 1 ∧ 1 ≤ n ∧
        (∃ c : ℝ, 0 < c ∧ k' - k = c • Λ.reciprocalVector h₀) ∧
        2 * Λ.interplanarSpacing h₀ * sin θ = (n : ℝ) * lam
    ((∃ h : Fin 3 → ℤ, laue h) ↔ ∃ (h₀ : Fin 3 → ℤ) (n : ℤ), bragg h₀ n) ∧
    (∀ (h h₀ : Fin 3 → ℤ) (n : ℤ), laue h → bragg h₀ n →
      h = n • h₀ ∧
      angle (-k) (Λ.reciprocalVector h₀) = π / 2 - θ ∧
      angle (Λ.reciprocalVector h₀) k' = π / 2 - θ ∧
      (ℝ ∙ Λ.reciprocalVector h₀)ᗮ.reflection k = k' ∧
      Λ.interplanarSpacing (n • h₀) = Λ.interplanarSpacing h₀ / (n : ℝ) ∧
      laue (n • h₀) ∧
      2 * Λ.interplanarSpacing (n • h₀) * sin θ = lam ∧
      (ℝ ∙ Λ.reciprocalVector (n • h₀))ᗮ.reflection k = k')

end WantedExt.Physics
