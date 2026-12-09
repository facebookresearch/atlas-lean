/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.EllipticCurve.MinimalDiscriminant

namespace MetaMathlibExt

@[expose] public section

open IsDedekindDomain NumberField WithZero

/-- **Global minimal Weierstrass models over ℚ.** Every elliptic curve over `ℚ` has a
Weierstrass model over `ℤ` with nonzero integer discriminant attaining the minimal discriminant
order at every rational prime simultaneously. Any two such models of the same curve are
related by an integral change of variables
`x = u² x' + r`, `y = u³ y' + u² s x' + t`, with `u = ±1` and `r, s, t ∈ ℤ`, and have equal
signed discriminants. Finite places are indexed by the height-one primes of `𝓞 ℚ ≃ ℤ`.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer,
2009, Chapter VIII, §8, Proposition VIII.8.2 and Corollary VIII.8.3, pp. 244–245 (existence),
and Chapter VII, Proposition VII.1.3(b), p. 186 (local uniqueness),
doi:10.1007/978-0-387-09494-6. -/
theorem_wanted exists_globalMinimalModel_unique (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (∃ (M : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      M.baseChange ℚ = C • E ∧ M.Δ ≠ 0 ∧
        ∀ v : HeightOneSpectrum (𝓞 ℚ),
          v.valuation ℚ (M.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ))) ∧
    ∀ (M₁ M₂ : WeierstrassCurve ℤ) (C₁ C₂ : WeierstrassCurve.VariableChange ℚ),
      M₁.baseChange ℚ = C₁ • E → M₂.baseChange ℚ = C₂ • E →
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        v.valuation ℚ (M₁.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ))) →
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        v.valuation ℚ (M₂.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ))) →
      ∃ C : WeierstrassCurve.VariableChange ℤ,
        C • M₁ = M₂ ∧ ((C.u : ℤ) = 1 ∨ (C.u : ℤ) = -1) ∧ M₁.Δ = M₂.Δ

end

end MetaMathlibExt
