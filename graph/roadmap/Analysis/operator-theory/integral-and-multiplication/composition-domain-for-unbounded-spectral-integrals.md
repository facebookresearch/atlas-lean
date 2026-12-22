# Exact domain of a composition of unbounded spectral integrals

Let $P$ be a projection-valued measure on the real Borel sets acting on a separable complex Hilbert space $H$, and put $\mu_x(E)=\|P(E)x\|^2$. For a complex Borel function $h:\mathbb R\to\mathbb C$, write $P(h)=\int h\,dP$ on its maximal domain $D_h=\{x\in H:\int |h|^2\,d\mu_x<\infty\}$: as in the real case of the linked spectral integration, $P(h)x$ is the norm limit of the bounded integrals $P(h_n)x$ with $h_n=h\,\mathbf 1_{\{|h|\le n\}}$, which are Cauchy because $\|P(h_n)x-P(h_m)x\|^2=\int|h_n-h_m|^2\,d\mu_x$ by multiplicativity and the adjoint rule of the bounded calculus.

If $f$ and $g$ are two such functions, the product in which $P(g)$ acts first has exactly the domain

$$D\big(P(f)P(g)\big)=D_g\cap D_{fg}.$$

On that intersection $P(f)P(g)x=P(fg)x$. Thus the composition is a restriction of $P(fg)$.

## Depends on

- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the bounded spectral integral $P(h)$ of a bounded Borel function, its multiplicativity and adjoint rule, and the cutoff construction of the unbounded integral.
- [Projection-valued measures on a Hilbert space](../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): the scalar measure associated with each vector is the diagonal coefficient of the spectral projections.
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the composition is defined only when both successive operations are defined.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the domain test uses square integrability with respect to the scalar measure of the input vector.

## Proof depends on

- [Spectral integral of a characteristic function](../spectral-theory/spectral-measures-and-integrals/integral/spectral-integral-indicator.md): with bounded cutoffs of $g$, multiplying by a Borel indicator applies the corresponding spectral projection. Taking squared norms and then limits gives $\mu_{P(g)x}(E)=\int_E |g|^2\,d\mu_x$ for $x\in D_g$.
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): pass from indicator tests to the nonnegative weight $|f|^2$. Thus $P(g)x\in D_f$ exactly when $\int |fg|^2\,d\mu_x$ is finite.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on the intersection of domains the squared errors in truncating $g$ and $fg$ tend to zero. This passes the bounded multiplication identity to the claimed vector equality.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.1, (3.22)–(3.23) and (3.26)–(3.28), p. 103; Theorem 3.2, (3.33), p. 104, and the proof of its product clause at the top of p. 105.
