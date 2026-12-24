# When absolute column sums bound a Schatten norm

Let $K$ be a compact operator on a separable complex Hilbert space with orthonormal basis $(e_k)$. Write $K_{jk}=\langle e_j,K e_k\rangle$, $d_k=\sum_j |K_{jk}|$, and $\|K\|_p=(\sum_m s_m(K)^p)^{1/p}$, where the singular values $s_m(K)$ are the square roots of the nonzero eigenvalues of $K^*K$, counted with multiplicity. Allow infinite sums. Then

$$\|K\|_p\le\left(\sum_k d_k^p\right)^{1/p}$$

for every $1\le p<\infty$ if $K=K^*$. Without self-adjointness the inequality still holds for $1\le p\le2$, but fails in general for every $p>2$.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Spectral theorem for compact normal operators](../spectral-theory/compact-normal-hilbert-basis.md)
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Expansion

A good expansion links:

- the bound $|\langle v,Kv\rangle|\le\sum_kd_k|\langle e_k,v\rangle|^2$ for self-adjoint $K$, from the equality of row and column sums
- Hölder's inequality for weighted sums of nonnegative numbers
- Parseval's identity and Bessel's inequality for orthonormal families
- a page for the singular values of a compact operator and the Schatten norm $\|K\|_p$

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181), AMS Graduate Studies in Mathematics 157 (2014), §6.3: (6.21)–(6.22), p. 165, for the Schatten norm defined through singular values; and Problem 6.13, printed p. 169, for the setting: a compact operator, its matrix entries in an orthonormal basis and their absolute column sums.

- Teschl, §6.3, Problem 6.13, p. 169, poses the column-sum bound for compact operators. Its diagonal domination hint, followed by Problem 6.12, proves the self-adjoint case; the exercise does not impose self-adjointness in its printed statement.

The distinction for general compact operators is derived here: the estimate holds for $1≤p≤2$, but there are counterexamples without self-adjointness for every $p>2$.
