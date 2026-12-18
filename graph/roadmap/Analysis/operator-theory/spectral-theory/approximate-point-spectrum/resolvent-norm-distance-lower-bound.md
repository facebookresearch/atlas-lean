# Resolvent norm lower bound by distance to the spectrum

Let $A:D(A)\to H$ be a closed, densely defined linear operator on a separable complex Hilbert space. For $w\in\rho(A)$, let $R_A(w)=(A-wI)^{-1}$, with $I$ the identity on $H$, and view $R_A(w)$ as a bounded operator from $H$ to $H$. Write $d(w,\sigma(A))=\inf_{\lambda\in\sigma(A)}|w-\lambda|$ for the distance to the spectrum. Then its operator norm satisfies

$$\|R_A(w)\|\ge \frac{1}{d(w,\sigma(A))}.$$

If $\sigma(A)$ is empty, the distance is taken to be $+\infty$ and the right-hand side is zero.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Closedness of a partial linear map](../partial-hilbert-operators/closed-partial-linear-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Resolvent disk for a closed operator](closed-operator-resolvent-disk.md)

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, second edition, American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §2.4, Theorem 2.16, equation (2.91), p. 85.
