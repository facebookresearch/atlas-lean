# Banach-valued Cauchy theorem on a star-shaped domain

Let F be a complex Banach space, U⊂C open and star-shaped, f:U→F complex differentiable, a≤b, and γ:[a,b]→U a closed piecewise C1 curve. Then integral_a^b γ'(s)·f(γ(s)) ds=0.

## Proof sketch

Form the real1-form ω(z)(h)=h f(z). Its real derivative is uv f_prime(z), hence symmetric; it is continuous because f is complex differentiable. The exact existing star-convex Poincare lemma in the complete real restriction of F gives a real potential φ with Dφ=ω. The complete finite-piece primitive/ordered-interval FTC comparison gives the endpoint difference along γ, which is0 because γ is closed. No scalarization, normalized-interval assumption or C1 derivative premise is needed.

## Depends on

- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md)
- [Bounded linear operators between normed spaces](../../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)
- [Complex curves on a finite interval with finitely many C1 pieces](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-piece-complex-curve.md)
- [The finite-piece integral of a real1-form](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-piece-real-one-form-integral.md)

## Proof depends on

- [A holomorphic vector function gives a closed real1-form](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/holomorphic-vector-function-closed-real-form.md)
- [Poincaré lemma for `1`-forms on star-convex open sets](../../../../real-functions/multivariable-calculus/poincare-lemma-for-differential-forms/exists-forall-has-fderiv-at-of-fderiv-sy.md)
- [A primitive integrates to endpoint values on a finite-piece curve](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-curve-primitive-telescoping.md)
- [A complex vector function defines the corresponding real1-form integral](../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/complex-function-one-form-integral-dictionary.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Complex-curve intermezzo, equation(2.14) and its full dual-functional proof, printed p.58.
