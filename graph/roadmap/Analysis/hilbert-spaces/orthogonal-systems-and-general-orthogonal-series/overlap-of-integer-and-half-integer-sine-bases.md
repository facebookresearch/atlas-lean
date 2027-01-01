# Changing between integer and half-integer sine bases

On $(0,\pi)$ put $\beta_j=j+1/2$ for $j\ge0$. The two sine expansions are transposes of one another:

$$
\sin(mx)=\sum_{j\ge0} C_{mj}\sin(\beta_jx),\qquad
\sin(\beta_jx)=\sum_{m\ge1} C_{mj}\sin(mx),\qquad
C_{mj}=\frac{(-1)^{m+j+1}2m}{\pi(m^2-\beta_j^2)}.
$$

Here $m\ge1$ is an integer. The normalized systems $e_m(x)=\sqrt{2/\pi}\sin(mx)$ for $m\ge1$ and $f_j(x)=\sqrt{2/\pi}\sin(\beta_jx)$ for $j\ge0$ are orthonormal bases of $L^2(0,\pi)$. Both equalities hold in $L^2(0,\pi)$, and the displayed real matrix is unitary as a change of orthonormal coordinates between these two bases: it sends half-integer coefficients to integer coefficients, and its transpose is its inverse. For fixed $m$ the first series converges absolutely and uniformly on $[0,\pi]$. For fixed $j$ the second converges to the displayed function in the open interval, but sums to zero at $x=\pi$ rather than $(-1)^j$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the equalities in Lebesgue $L^2$ identify functions up to null sets; the separate endpoint statements concern the pointwise sums.
- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): the substitution $x=\pi y$ carries it to the basis $(e_m)$ of $L^2(0,\pi)$.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [An infinite-dimensional separable Hilbert space is isometrically isomorphic to $\ell^2$](../separable-hilbert-spaces/separable-hilbert-iso-l2.md)
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md)

## Expansion

- The half-integer system $(f_j)_{j\ge0}$ is an orthonormal basis of $L^2(0,\pi)$ (Ivrii, (4.5.14)–(4.5.17), pp. 159–161).
- Rescaling an orthonormal basis of $L^2([0,1])$ to one of $L^2(0,\pi)$ by the substitution $x=\pi y$.
- The Weierstrass M-test for uniform and absolute convergence of a series of bounded functions.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=174), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Each expansion is posed as an exercise in the Problems to §§4.3–4.5, Problem 4(f) and Problem 6(d), printed p. 164. For the coefficient normalization and parity extension see (4.5.12)–(4.5.17), pp. 159–161. The main result is derived here.
