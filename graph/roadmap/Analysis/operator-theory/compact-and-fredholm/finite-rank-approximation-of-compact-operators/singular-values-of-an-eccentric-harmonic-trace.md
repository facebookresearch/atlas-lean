# Best finite-rank approximation of an eccentric circle trace

Let $D$ be the open unit disk and $B=\{z:|z-d|<s\}$, where $0\le d<1$ and $0<s<1-d$ (rotate the picture for a nonreal center). For complex-valued boundary data $F$ on $\partial D$, square-integrable for arclength, let $TF$ be the restriction to $\partial B$ of the harmonic Poisson extension of $F$ to $D$ (the Poisson integral of its real and imaginary parts). For each of the Hilbert space norms below, each the square root of the integral of $|F|^2$ against the stated measure on the circle, write $e_N(T)=\inf_{\operatorname{rank}L\le N}\|T-L\|$, $N=0,1,\ldots$, with bounded linear approximants. Put

$$
 l=\operatorname{arctanh}(d-s),\quad h=\operatorname{arctanh}(d+s),\quad p=\tanh((h+l)/2),\qquad q=\tanh((h-l)/2).
$$

Thus $0<q<1$ and $p\in B$. The following distinguish the choice of boundary norms from the choice of admissible data.

- **All harmonic data, harmonic measure.** Give the input and output circles their respective harmonic measures for $D$ and $B$, both evaluated at $p$. In these $L^2$ norms the singular values are exactly $1,q,q,q^2,q^2,\ldots$, and $e_N(T)=q^{\lceil N/2\rceil}$.
- **All harmonic data, arclength.** Use arclength normalized separately to mass one on each circle. Put $b_0=p$, $b_1=|p-d|/s$ and $K=\sqrt{(1+b_0)(1+b_1)/((1-b_0)(1-b_1))}$. Then $K^{-1}q^{\lceil N/2\rceil}\le e_N(T)\le K q^{\lceil N/2\rceil}$, so $\lim_{N\to\infty}e_N(T)^{1/N}=\sqrt q$. This is an exact **rate**, not a formula for the individual arclength singular values.
- **Holomorphic data, arclength.** In those same normalized arclength norms, restrict the domain to the Hardy space $H^2(D)$ of analytic boundary data: the $L^2$ closure of the holomorphic polynomials on $\partial D$. The singular values are exactly $\sqrt{q/s}\,q^n$, $n=0,1,\ldots$, each once. In particular the best rank-$N$ error is exactly $\sqrt{q/s}\,q^N$.

All three trace operators are compact. In the last case one may use the analytic trace subspace on the target circle (the $L^2$ closure of the holomorphic polynomials on $\partial B$) or the whole complex $L^2$ target; the nonzero singular values are the same.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Harmonic measure](../../../potential-theory/perron-method-and-harmonic-measure/is-harmonic-measure.md)
- [Hardy-space point evaluation as a Taylor series](../../../complex-analysis/analytic-function-spaces/hardy-space/hardy-eval-eq-tsum.md)
- [Dirichlet problem on a disc](../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md)
- [Poisson Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral.md)

## Proof depends on

- [Blaschke factors](../../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)
- [Harmonic functions composed with holomorphic maps are harmonic](../../../potential-theory/comp-analytic-at.md)
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)

## Expansion

A good expansion links:

- The disc automorphism $z\mapsto(z-p)/(1-pz)$ maps $\partial B$ onto the circle $|w|=q$ and $B$ onto $|w|<q$; no page yet. Related: [Images of plane circles and lines under Möbius transformations](../../../complex-analysis/mobius-transformations/mobius-transformations-map-circles-and-lines-to-circles-and-lines.md) and [Extension of a disc automorphism to the closed disc](../../../complex-analysis/geometric-function-theory/injective-holomorphic-maps/extension-of-a-disc-automorphism-to-the-closed-disc.md).
- Fourier-series form of the Poisson integral on the disk: at $re^{i\theta}$ it equals $\sum_k\hat F(k)r^{|k|}e^{ik\theta}$; no page yet.
- Harmonic measure of a disk at an interior point is the Poisson kernel times normalized arclength, and harmonic measure is carried to harmonic measure by a conformal map; no page yet.
- Conformal invariance of the Poisson extension under disc automorphisms, for square-integrable boundary data; no page yet.
- Weighted composition by the disc automorphism $\psi(w)=(w+p)/(1+pw)$, $F\mapsto\sqrt{\psi'}\,(F\circ\psi)$, is a unitary map of $L^2$ of the circle that preserves $H^2(D)$; no page yet.
- Singular values and best rank-$N$ errors of an operator that maps an orthonormal basis to a decreasing null sequence of multiples of an orthonormal family; no page yet. Finite-dimensional case: [Attainment by truncating a singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/finrank-range-and-op-norm-sub-svd-trunca.md).
- [Finite-rank approximation of compact operators](exists-finite-rank-approx.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the disk Poisson formula, which gives the harmonic Poisson extension of boundary data. The main result is derived here.
