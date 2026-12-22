# Adjoint domain for an unbounded complex spectral integral

Let $P$ be a projection-valued measure on the Borel subsets of $\mathbb R$ acting on a separable complex Hilbert space $H$. For $x\in H$ put $\mu_x(E)=\|P(E)x\|^2$. Let $f:\mathbb R\to\mathbb C$ be Borel and not necessarily bounded. Write $T_f=\int f\,dP$ on its maximal domain $D_f=\{x:\int |f|^2\,d\mu_x<\infty\}$, where the integral operator acts by norm limits of its bounded truncations.

The Hilbert adjoint is the spectral integral of the conjugate symbol, with equality of domains as well as actions:

$$D(T_f^*)=D_{\overline f}=D_f,\qquad T_f^*x=T_{\overline f}x\quad(x\in D_f).$$

The operator is normal: on this common domain the squared norms of $T_fx$ and $T_f^*x$ both equal $\int |f|^2\,d\mu_x$.

## Depends on

- [Projection-valued measures on a Hilbert space](../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): the diagonal coefficient is a finite positive measure; the spectral cutoffs are orthogonal projections.
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the adjoint is defined by testing against the whole original domain, so a formal pairing on the common domain does not yet identify it.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the maximal-domain condition is square integrability with respect to the measure of the input vector.
- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the bounded spectral integral $T_h$ of a bounded complex Borel function $h$, whose norm limits on $D_f$ define $T_f$. In the proof, multiplicativity, adjoint preservation and the coefficient formula give $\|T_hx\|^2=\int|h|^2\,d\mu_x$, which also constructs the norm limits for complex $f$ on $D_f$.

## Proof depends on

- [Adjoint preservation by spectral integration](../spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integral-star.md): each bounded truncation has adjoint given by conjugating the truncated function.
- [Spectral integral of a characteristic function](../spectral-theory/spectral-measures-and-integrals/integral/spectral-integral-indicator.md): write $E_n=\{|f|\le n\}$ and $f_n=f\mathbf1_{E_n}$. Then $P(E_n)$ sends every vector into $D_f$ and $T_fP(E_n)=T_{f_n}$. Since $E_n$ increases to $\mathbb R$, countable additivity of $P$ gives $P(E_n)y\to y$ for every $y\in H$, so $D_f$ is dense and $T_f^*$ is defined (Teschl, p. 103). Testing the adjoint against those vectors gives $T_{\overline{f_n}}x=P(E_n)T_f^*x$ on the adjoint domain.
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): the squared norms of the truncated adjoints increase to $\int|f|^2\,d\mu_x$; their bound by $\|T_f^*x\|^2$ proves the reverse domain inclusion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.1, (3.26)–(3.28), p. 103, and Theorem 3.2, (3.29)–(3.31) with the adjoint and normality proof, p. 104. The preceding paragraph on p. 104 specifies the common-domain norm test for an unbounded normal operator.
