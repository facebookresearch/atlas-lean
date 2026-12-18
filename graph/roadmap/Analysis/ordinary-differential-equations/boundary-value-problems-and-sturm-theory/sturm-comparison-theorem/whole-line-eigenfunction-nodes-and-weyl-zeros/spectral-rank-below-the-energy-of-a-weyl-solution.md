# Spectral rank below the energy of a Weyl solution

Let $q$ be real and locally integrable on $\mathbb R$ with $\sup_{j\in\mathbb Z}\int_j^{j+1}|q|<\infty$. Let $H$ be the lower-semibounded self-adjoint realization of $-d^2/dx^2+q$ given by the form $h[u]=\int_{\mathbb R}(|u'|^2+q|u|^2)\,dx$ on $H^1(\mathbb R)$. At a real energy $\lambda$ suppose $u_+(\lambda,\cdot)$ or $u_-(\lambda,\cdot)$ is a nonzero real Weyl solution: it and its first derivative are locally absolutely continuous, it solves $-u''+qu=\lambda u$ almost everywhere, and it is square integrable at the chosen end, $+\infty$ or $-\infty$, respectively. If it has $m$ zeros on the line, then

$$\dim\operatorname{ran} P_H(({-\infty},\lambda))\ge m,$$

where $P_H$ is the spectral projection measure. Consequently neither end's Weyl solution can have a zero when $\lambda<\inf\sigma(H)$. The upper endpoint of the projection interval is excluded. No existence of a square-integrable solution at every real energy is asserted.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Representation of a densely defined closed nonnegative form](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): shift $h$ by $b\|\cdot\|^2$ so the form is nonnegative, closed with form norm equivalent to the $H^1$ norm; subtract $bI$ from the represented operator.
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): here $k=1$, $p=2$, in one dimension; for complex functions apply the weak-derivative definition to the real and imaginary parts.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): local absolute continuity means this condition on every compact subinterval.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): shift $H$ by $b$ so that $H+bI\ge0$. For a form vector $v$, $h[v]+b\|v\|^2=\|(H+bI)^{1/2}v\|^2$; spectral integration of the square root therefore gives $h[v]=\int t\,d\mu_v(t)$ without requiring $v\in D(H)$.
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): on the complement of the open lower-energy projection the energy is at least the cutoff; equality forces spectral support at the cutoff alone.
- [Initial-data uniqueness for the Schrödinger equation](schrodinger-initial-data-uniqueness.md)

## Expansion

Attach the one-ended trial-space construction of Corollary 9.41 (p. 254) and its restriction argument (9.127). On the square-integrable side of the cut, justify that the $m$ pieces extended by zero belong to $H^1(\mathbb R)$, span an $m$-dimensional space, and satisfy $h[v]=\lambda\|v\|_{L^2(\mathbb R)}^2$ for every vector $v$ in that space. Account for the boundary term at the square-integrable end. In the projection argument, apply initial-data uniqueness at an interior point of the omitted open tail to rule out a nonzero cutoff-energy eigenfunction vanishing there.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=266), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, Corollary 9.41 immediately after Theorem 9.40, p. 254, with its reference to the restriction argument (9.127); §9.2, Lemma 9.7 and the endpoint solution construction, pp. 224–225; §4.5, projection argument for Theorem 4.15(i), pp. 141–142. For the solution representative see §9.1, (9.1), (9.3) and Theorem 9.1, pp. 217–218. The form-domain spectral integral (first absolute moment, not second moment) is §3.1, (3.52)–(3.53), p. 109. For the shifted form and its norm see Lemmas 9.32–9.33, (9.119)–(9.121), pp. 250–251.
