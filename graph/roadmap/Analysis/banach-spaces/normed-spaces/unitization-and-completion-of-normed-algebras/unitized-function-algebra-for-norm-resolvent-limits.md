# The unitized function algebra detected by norm-resolvent convergence

For a bounded Borel function $f:\mathbb R\to\mathbb C$, the following are equivalent:

1. Whenever self-adjoint $A_n,A$ on a separable complex Hilbert space satisfy $\|(A_n-iI)^{-1}-(A-iI)^{-1}\|\to0$, one has $\|f(A_n)-f(A)\|\to0$.
2. The same implication holds just for diagonal operators of compact resolvent on $\ell^2(\mathbb N)$, with each $A_n$ obtained by changing only one diagonal entry of $A$.
3. $f\in\mathbb C1+C_0(\mathbb R)$: $f$ is continuous on the line and approaches a single finite value as $|x|\to\infty$.

Thus adjoining constants to the algebra of continuous functions vanishing at infinity gives the entire algebra of universal tests. Having two distinct finite limits at the two ends is not enough. Here $f(A)$ is the bounded integral of $f$ against the projection-valued measure of $A$, which uses the value of $f$ at every point, not just its Lebesgue almost-everywhere class; norms are operator norms; and an operator $A$ has compact resolvent when $(A-iI)^{-1}$ is compact, meaning that it maps the unit ball to a set with compact closure. Each diagonal operator here has its maximal domain: for entries $a_j\in\mathbb R$, this means the vectors $u$ with $\sum_j |a_j u_j|^2<\infty$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [The operator norm is submultiplicative](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Unital star homomorphism of bounded spectral integration](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integral-star-alg-hom.md)
- [Difference bound for bounded spectral integrals](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/integral/norm-spectral-integral-sub-le.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), AMS Graduate Studies in Mathematics 157 (2014), §6.6, (6.49), printed p. 179: norm-resolvent convergence. The main result is derived here.

## Expansion

- Norm-resolvent continuity of the calculus for functions in $\mathbb C1+C_0(\mathbb R)$: Teschl, 2nd ed., §6.6, Theorem 6.31, printed p. 179.
- Calculus of a real diagonal operator on $\ell^2(\mathbb N)$ with maximal domain: it is self-adjoint and $g(A)$ is the diagonal operator with entries $g(a_j)$.
- The operator norm of a bounded diagonal operator is the supremum of the moduli of its entries.
- A diagonal operator whose entries tend to zero is compact.
- A page defining compact operators on a Hilbert space.
