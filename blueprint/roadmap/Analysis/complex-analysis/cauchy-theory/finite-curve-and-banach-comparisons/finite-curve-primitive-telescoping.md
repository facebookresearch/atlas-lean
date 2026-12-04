# A primitive integrates to endpoint values on a finite-piece curve

Let F be a complex Banach space, U⊂C open, phi:C→F with HasFDerivAt R phi (omega(z)) z for every z∈U, and omega:C→(C→L[R]F) continuous on U. For finite-piece C1 curve data gamma:[a,b]→U, I_gamma(omega)=phi(gamma(b))-phi(gamma(a)). Only the restrictions to U are used.

## Proof sketch

On each open piece the real chain rule gives derivative of φ∘γ equal to ω(γ(t))(γ_prime(t)). The composition is continuous on the closed piece; its derivative integrand is continuous there using the piece derivative and ω, hence interval-integrable. Apply the actual complete-real-codomain ordered-interval FTC to F with restricted real scalars, then sum the endpoint differences. They telescope. The a=b case is0.

## Depends on

- [Complex curves on a finite interval with finitely many C1 pieces](finite-piece-complex-curve.md)
- [The finite-piece integral of a real1-form](finite-piece-real-one-form-integral.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Roland Schnaubelt, Spectral Theory, Karlsruhe Institute of Technology summer2025 lecture notes, dated30 July2025 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/st-skript.pdf), §5.1, Banach curve integrals and scalarization, equations(5.1)–(5.2), printed p.109.
- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean), intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le, complete-codomain hypotheses and proof, lines1111 and1140–1144.
