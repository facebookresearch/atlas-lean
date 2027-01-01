# When absolute column sums bound a Schatten norm

Let $K$ be a compact operator on a separable complex Hilbert space with orthonormal basis $(e_k)$. Write $K_{jk}=\langle e_j,K e_k\rangle$, $d_k=\sum_j |K_{jk}|$, and $\|K\|_p=(\sum_m s_m(K)^p)^{1/p}$, where the singular values $s_m(K)$ are the square roots of the nonzero eigenvalues of $K^*K$, counted with multiplicity. Allow infinite sums. Then

$$\|K\|_p\le\left(\sum_k d_k^p\right)^{1/p}$$

for every $1\le p<\infty$ if $K=K^*$. Without self-adjointness the inequality still holds for $1\le p\le2$, but fails in general for every $p>2$.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Completeness in the Schatten norm](../compact-and-fredholm/compact-operators/completeness-in-the-schatten-norm.md), for the singular values $s_m(K)$ and the Schatten norm $\|K\|_p$ of a compact operator.

## Proof depends on

- [For a bounded self-adjoint operator on a separable Hilbert space, the quadratic form is bounded by the absolute column sums of its matrix](quadratic-form-bounded-by-absolute-column-sums.md), for the diagonal bound $|\langle v,Kv\rangle|\le\sum_kd_k|\langle e_k,v\rangle|^2$ in the self-adjoint case.
- [Spectral theorem for compact normal operators](../spectral-theory/compact-normal-hilbert-basis.md), for an orthonormal eigenbasis of a compact self-adjoint $K$.
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md), for the convex function $t\mapsto|t|^p$ against the probability weights $|\langle e_k,u_m\rangle|^2$ over $k$.
- [Bessel's inequality](../../hilbert-spaces/separable-hilbert-spaces/bessel-inequality.md), for $\sum_m|\langle e_k,u_m\rangle|^2\le1$ over an orthonormal family $(u_m)$.
- [Nonnegative integration against a sum of weighted point masses](../../../MeasureTheory/integration/weighted-point-masses/lintegral-weighted-point-masses-of-measu.md), for writing weighted sums over the basis as integrals against a weighted counting measure.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), with counting measures, for interchanging the sums over $m$ and $k$.
- [Parseval’s identity for a Hilbert basis](../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md), for $\sum_k|\langle e_k,u\rangle|^2=\|u\|^2$.

## Expansion

- Settle [For a bounded self-adjoint operator on a separable Hilbert space, the quadratic form is bounded by the absolute column sums of its matrix](quadratic-form-bounded-by-absolute-column-sums.md), an own result whose derivation is given with the change that adds it.
- Check the column-sum statement against [Teschl, *Mathematical Methods in Quantum Mechanics*][teschl2014mathematical], §6.3, Problem 6.13, printed p. 169, and the Schatten norm against (6.21)–(6.22), p. 165.
- State on pages of their own the bound for general compact operators when $1\le p\le2$ and the counterexamples for every $p>2$.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181), AMS Graduate Studies in Mathematics 157 (2014), §6.3: (6.21)–(6.22), p. 165, for the Schatten norm defined through singular values; and Problem 6.13, printed p. 169, for the setting: a compact operator, its matrix entries in an orthonormal basis and their absolute column sums.

- Teschl, §6.3, Problem 6.13, p. 169, poses the column-sum bound for compact operators. Its diagonal domination hint, followed by Problem 6.12, proves the self-adjoint case; the exercise does not impose self-adjointness in its printed statement.

The distinction for general compact operators is derived here: the estimate holds for $1≤p≤2$, but there are counterexamples without self-adjointness for every $p>2$.
