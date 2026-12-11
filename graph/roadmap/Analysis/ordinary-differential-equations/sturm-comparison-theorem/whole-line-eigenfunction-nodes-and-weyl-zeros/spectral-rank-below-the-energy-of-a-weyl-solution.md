# Spectral rank below the energy of a Weyl solution

Let $q$ be real and locally integrable on $\mathbb R$ with $\sup_{j\in\mathbb Z}\int_j^{j+1}|q|<\infty$. Let $H$ be the lower-semibounded self-adjoint realization of $-d^2/dx^2+q$ given by the form $h[u]=\int_{\mathbb R}(|u'|^2+q|u|^2)\,dx$ on $H^1(\mathbb R)$. At a real energy $\lambda$ suppose $u_+(\lambda,\cdot)$ or $u_-(\lambda,\cdot)$ is a nonzero real Weyl solution: it solves $-u''+qu=\lambda u$ and is square integrable at the chosen end, $+\infty$ or $-\infty$, respectively. If it has $m$ zeros on the line, then

$$\dim\operatorname{ran} P_H(({-\infty},\lambda))\ge m,$$

where $P_H$ is the spectral projection measure. Consequently neither end's Weyl solution can have a zero when $\lambda<\inf\sigma(H)$. The upper endpoint of the projection interval is excluded. No existence of a square-integrable solution at every real energy is asserted.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): on the complement of the open lower-energy projection the energy is at least the cutoff; equality forces spectral support at the cutoff alone.

## Expansion

Attach the endpoint version of the form trial argument in Corollary 9.41, p. 254: retain the end at which the Weyl solution is square integrable and cut off before the other end. To exclude equality on the complementary spectral subspace, use that a global eigenfunction cannot vanish on an open interval (uniqueness for the differential equation).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=266), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, Corollary 9.41 immediately after Theorem 9.40, p. 254, with its reference to the restriction argument (9.127); §9.2, Lemma 9.7 and the endpoint solution construction, pp. 224–225; §4.5, projection argument for Theorem 4.15(i), pp. 141–142.
