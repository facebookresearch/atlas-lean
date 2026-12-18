# Strict resolvent positivity below the spectral bottom

On $L^2(\mathbb R^n)$ let $H=-\Delta+V$ with real multiplication potential $V$. Suppose $H$ is self-adjoint, bounded below and has $C_c^\infty(\mathbb R^n)$ as a core, meaning that its restriction to these test functions has closure $H$. Put $E_0=\inf\sigma(H)$. For real $\lambda<E_0$, the bounded resolvent $(H-\lambda I)^{-1}$ improves positivity. In particular its pairing with any two nonzero nonnegative $L^2$ functions is strictly positive.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Preserving and improving positivity in $L^2$](preserving-and-improving-positivity-in-l2.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Essentially self-adjoint operator and core](../symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md)

## Proof depends on

- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the Laplace formula integrates the heat operators.
- [Testing positivity by pairings](testing-positivity-by-pairings.md)
- [Strict positivity for the free heat and resolvent operators](strict-positivity-for-the-free-heat-and-resolvent-operators.md): the free heat operator improves positivity in the invariant cone step.
- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Strong resolvent convergence from convergence on a core](core-to-strong-resolvent.md)
- [Heat semigroup convergence under a common lower bound](heat-limits-with-common-lower-bound.md)

## Expansion

For the positivity-preserving semigroup approximation in the proof of Theorem 10.13, p. 273, identify the concrete approximants, establish their positivity preservation, verify the domain and core convergence hypotheses and the required lower bounds for each semigroup limit, and pass positivity preservation to the limiting heat operators. Attach the invariant-cone argument using the strict positivity of the free heat operator. Attach the Laplace-resolvent passage for real $\lambda<\inf\sigma(H)$, including convergence of the integral and strict positivity of its pairing against any two nonzero nonnegative $L^2$ functions.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=285), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.5, proof of Theorem 10.13, p. 273, in particular its final resolvent pairing before the eigenfunction argument; §10.1, (10.1), p. 257, for the real potential; §2.4, (2.69)–(2.71), p. 83.
