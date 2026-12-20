# Plane waves as translation eigenvectors in tempered distributions

For $k\in\mathbb R^n$, let $T_k$ be the regular tempered distribution of the plane wave $x\mapsto e^{-ik\cdot x}$. Thus $\langle T_k,\varphi\rangle=\int_{\mathbb R^n}e^{-ik\cdot x}\varphi(x)\,dx$ on smooth complex tests whose derivatives of every order decay faster than any reciprocal power. For $h\in\mathbb R^n$ use $\tau_h f(x)=f(x-h)$ and $\langle\tau_h T,\varphi\rangle=\langle T,\tau_{-h}\varphi\rangle$. Then

$$\tau_h T_k=e^{ik\cdot h}T_k.$$

Thus the eigenvector equality here is in the continuous dual of Schwartz space.

## Depends on

- [Regular tempered distributions of polynomially weighted integrable functions](../../../distributions/tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Tempered distribution](../../../distributions/tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Schwartz functions and their seminorm topology](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): translating the integration variable in the pairing replaces the exponential by its value at $x-h$, which factors as $e^{ik\cdot h}e^{-ik\cdot x}$.
- [Translation, modulation, and time-frequency shift operators](../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): translations act continuously on Schwartz tests, so their transposes act on the continuous dual.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §11.9, pp. 313–314](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=27), for the plane-wave identity and its interpretation in the tempered dual; [§11.2, Example 11.6, (11.7), p. 292](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=6), for the regular distribution pairing, and [§11.3, Example 11.16, p. 297](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=11), for translation by duality.
