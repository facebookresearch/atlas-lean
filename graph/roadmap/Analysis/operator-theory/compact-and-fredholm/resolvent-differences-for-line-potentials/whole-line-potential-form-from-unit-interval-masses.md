# Whole-line potential form from unit-interval masses

Let $H_0=-d^2/dx^2$ on complex $L^2(\mathbb R,dx)$ with domain $H^2(\mathbb R)$ and free form $h_0[u]=\int_{\mathbb R}|u'|^2\,dx$ on $H^1(\mathbb R)$. For a real $q\in L^1_{\rm loc}(\mathbb R)$ put $m_j(q)=\int_j^{j+1}|q(x)|\,dx$ for $j\in\mathbb Z$. If $\sup_j m_j(q)<\infty$, the potential form $v_q[u]=\int_{\mathbb R}q(x)|u(x)|^2\,dx$ is relatively form bounded with bound zero: for each $a>0$ there is a $b\ge0$ with $|v_q[u]|\le a h_0[u]+b\|u\|_2^2$ on $H^1(\mathbb R)$. The form sum $h_0+v_q$ on this domain defines a lower-semibounded self-adjoint operator, denoted $H_q$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Representation of a densely defined closed nonnegative form](../../spectral-theory/closed-nonnegative-form-representation.md): apply closed nonnegative form representation after a lower shift; the relative form estimate and KLMN give the required closedness.

## Expansion

Attach the unit-interval supremum estimate (9.119), Lemma 9.32, p. 250, and its summation with multiplier $|q|^{1/2}$ in the proof of Lemma 9.33, p. 251.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=262), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, (9.117)–(9.118) and Lemma 9.33, form part (9.121), p. 250, proof and form-domain conclusion on p. 251; §6.5, (6.41) and Theorem 6.24, pp. 174–175.
