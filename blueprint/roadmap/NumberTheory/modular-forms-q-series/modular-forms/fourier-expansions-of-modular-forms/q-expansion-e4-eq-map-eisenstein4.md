# The `q`-expansion of `E₄` has integer coefficients

The `q`-expansion
(`UpperHalfPlane.qExpansion 1`) of the weight-`4` Eisenstein series `ModularForm.E₄` is the image
in `ℂ⟦X⟧` of the integer power series `ModularCurve.eisenstein4 = 1 + 240 ∑_{n ≥ 1} σ₃(n) Xⁿ`,
whose constant term is `1` (`ModularCurve.constantCoeff_eisenstein4`).

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 19, Lemma 19.5, p. 3: "g₂(τ) = (4π⁴/3)(1 + 240 ∑\_\{n=1\}^∞ σ₃(n)qⁿ)", with "σₖ(n) = ∑\_\{d|n\} dᵏ" and "q = e^\{2πiτ\}"; the normalization `g₂ = (4π⁴/3) E₄` is not proved here.
