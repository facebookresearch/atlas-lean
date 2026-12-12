# Changing between integer and half-integer sine bases

On $(0,\pi)$ put $\beta_j=j+1/2$ for $j\ge0$. The two sine expansions are transposes of one another:

$$
\sin(mx)=\sum_{j\ge0} C_{mj}\sin(\beta_jx),\qquad
\sin(\beta_jx)=\sum_{m\ge1} C_{mj}\sin(mx),\qquad
C_{mj}=\frac{(-1)^{m+j+1}2m}{\pi(m^2-\beta_j^2)}.
$$

Here $m\ge1$ is an integer. Both equalities hold in $L^2(0,\pi)$, and the displayed real matrix is unitary as a change of orthonormal coordinates: it sends half-integer coefficients to integer coefficients, and its transpose is its inverse. For fixed $m$ the first series converges absolutely and uniformly on $[0,\pi]$. For fixed $j$ the second converges to the displayed function in the open interval, but sums to zero at $x=\pi$ rather than $(-1)^j$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the equalities in Lebesgue $L^2$ identify functions up to null sets; the separate endpoint statements concern the pointwise sums.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescaling the interval gives the normalized integer sine basis $\sqrt{2/\pi}\sin(mx)$. For the half-integer system, extend a function evenly across $\pi$ to $(0,2\pi)$. Its sine coefficients against $\sin(nx/2)$ are zero for even $n$ by reflection, and twice the original integrals for odd $n$. Completeness on the doubled interval therefore gives completeness of the half-integer system; direct integration gives its squared norms $\pi/2$ and pairwise orthogonality. The real argument applies to real and imaginary parts.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the common coefficient is $(2/\pi)\int_0^\pi\sin(mx)\sin(\beta_j x)\,dx$. Writing the product as half the difference of the two cosines gives $\pi^{-1}[\sin((m-\beta_j)\pi)/(m-\beta_j)-\sin((m+\beta_j)\pi)/(m+\beta_j)]$. The two numerators are opposite, giving the formula in the statement. For fixed $m$ the bound $|C_{mj}|=O((1+j)^{-2})$ gives an absolutely uniformly convergent series. Its continuous sum equals $\sin(mx)$ in $L^2$, so it agrees everywhere.
- [An infinite-dimensional separable Hilbert space is isometrically isomorphic to $\ell^2$](../separable-hilbert-spaces/separable-hilbert-iso-l2.md): taking coordinates in either normalized basis is an isometric isomorphism onto $\ell^2$. The composition of one coordinate map with the inverse of the other has these overlaps as matrix entries. Both bases use the same normalization, so the coefficients for the unnormalized sine expansions are unchanged.
- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-pointwise-convergence.md): for the second expansion the odd $2\pi$-periodic extension of $\sin(\beta_jx)$ is piecewise smooth. Its one-sided limits agree throughout the open interval and are opposites at $\pi$. Its ordinary Fourier partial sums are exactly the integer sine partial sums, so they converge to the stated interior and endpoint values.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=174), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Each expansion is posed as an exercise in the Problems to §§4.3–4.5, Problem 4(f) and Problem 6(d), printed p. 164. For the coefficient normalization and parity extension see (4.5.12)–(4.5.17), pp. 159–161. The explicit common matrix, its unitarity and the contrast in endpoint convergence are deductions from those expansions.
