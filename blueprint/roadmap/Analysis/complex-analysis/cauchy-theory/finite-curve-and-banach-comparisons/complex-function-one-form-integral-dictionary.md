# A complex vector function defines the corresponding real1-form integral

For finite-piece curve data gamma, a complex Banach space F and h:C→F continuous on its trace, set omega_h^C(z)(v)=v•h(z) and omega_h^R(z)=(omega_h^C(z)).restrictScalars R. Then I_gamma(omega_h^R) equals the scalar-weighted finite integral integral_gamma h. For its normalized native path, the real and complex one-form curve-integral values agree.

## Proof sketch

The scalar-action map is bounded real linear with operator norm||h(z)||, and real restriction preserves its action v↦v h(z). Thus the finite integrands are exactly γ_prime_j(t) h(γ(t)). For a native path, the already existing curveIntegral_restrictScalars theorem gives equality of the real and complex1-form native integrals. This is a typed use of that source result, not a new scalar-restriction proof task.

## Depends on

- [Complex curves on a finite interval with finitely many C1 pieces](finite-piece-complex-curve.md)
- [The finite-piece integral of a real1-form](finite-piece-real-one-form-integral.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Bounded linear operators between normed spaces](../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Proof depends on

- [The native curve integral equals its ordinary derivative integral](../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/native-curve-integral-ordinary-derivative.md)

## Sources

- Roland Schnaubelt, Spectral Theory, Karlsruhe Institute of Technology summer2025 lecture notes, dated30 July2025 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/st-skript.pdf), §5.1, Banach curve integrals and scalarization, equations(5.1)–(5.2), printed p.109.
- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean), curveIntegral_eq_intervalIntegral_deriv, applied with real and complex scalars; normed real restrictions, lines148–158.
- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean), curveIntegral_restrictScalars and integrability equivalence, full proofs, lines444–455.
