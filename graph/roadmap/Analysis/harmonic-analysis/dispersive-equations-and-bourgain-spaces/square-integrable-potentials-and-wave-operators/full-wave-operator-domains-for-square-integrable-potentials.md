# Full wave-operator domains for square-integrable potentials

Let $V\in L^2(\mathbb R^3)$ be real. On $L^2(\mathbb R^3)$ take $H_0=-\Delta$ and the self-adjoint operator $H=H_0+V$ on $D(H)=D(H_0)=H^2(\mathbb R^3)$. For every $\psi\in L^2(\mathbb R^3)$ both limits

$$\Omega_\pm\psi=\lim_{t\to\pm\infty}e^{itH}e^{-itH_0}\psi$$

exist in $L^2$ norm. This gives the entire free Hilbert space as each wave operator’s domain; it does not identify its range with the whole perturbed Hilbert space.

## Depends on

- [Self-adjointness of the free Laplacian](../../../operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [The unitary exponential of a self-adjoint operator](../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order two, exponent two and dimension three on the real and imaginary parts.

## Proof depends on

- [Integrable large-time interaction on each time ray](integrable-large-time-interaction-on-each-time-ray.md): control the two infinite-time tails for a dense set, not the integral from zero for every free state.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the unitary factors come from the bounded measurable calculus of the two self-adjoint operators.

## Expansion

Attach the self-adjoint domain and graph estimate in (10.2)–(10.3), the free group’s preservation of the graph norm (Theorem 5.1), Cook’s criterion (12.11), and closure of the convergence domains (Lemma 12.1). Apply the tail bound on the dense smooth compactly supported test space; control compact times separately before using closedness to pass to all free states.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=297), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.1, (12.3), Lemma 12.1, Lemma 12.3 and Theorem 12.4, pp. 283–285; distinguish the range requirement (12.15), p. 285. For the operator domain see §10.1, Lemma 10.1 and Theorem 10.2, (10.2)–(10.3), pp. 257–258; compact-time evolution on the free graph domain uses Theorem 5.1, pp. 145–146.
