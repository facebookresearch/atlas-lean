# Normalized Hardy restriction to an eccentric circle

Let $D=\{z\in\mathbb C:|z| < 1\}$ and $B=\{z\in\mathbb C:|z-d| < s\}$, with $0\le d < 1$ and $0 < s < 1-d$. For a general center, rotate it to the nonnegative real axis. Set

$$
\ell=\operatorname{arctanh}(d-s),\qquad h=\operatorname{arctanh}(d+s),\qquad
p=\tanh\frac{h+\ell}{2},\qquad q=\tanh\frac{h-\ell}{2}.
$$

Use complex $L^2$ on each boundary circle with arclength divided by its circumference. Thus the squared norm is the average of the squared modulus. For $U=D$ or $B$, let $H^2(U)$ be the closure in this boundary norm of the holomorphic polynomials restricted to $\partial U$.

For $F\in H^2(D)$, let $TF$ be the restriction to $\partial B$ of the Poisson extension of $F$ to $D$, taken on its real and imaginary parts. The map $T$ takes values in $H^2(B)$. With this target or with the entire space $L^2(\partial B)$, $T$ is compact and has the same nonzero singular values, each simple:

$$
\sqrt{\frac qs}\,q^j,\qquad j=0,1,2,\ldots.
$$

For every integer $N\ge 0$ and either target, the best error in operator norm over bounded complex linear maps $L$ from $H^2(D)$ into that target is

$$
e_N(T)=\inf_{\operatorname{rank}L\le N}\|T-L\|=\sqrt{\frac qs}\,q^N.
$$

For concentric circles $p=0$ and $q=s$, so the prefactor is one.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) and [Poisson Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral.md)
- [The boundary Hardy space as a closure of holomorphic traces](../../../complex-analysis/analytic-function-spaces/hardy-space/boundary-traces-and-szego-kernels/boundary-trace-closure.md), here on disks with normalized arclength.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md) for singular values as the square roots of the positive eigenvalues of $T^*T$.

## Proof depends on

- [Eccentric harmonic traces in centered coordinates](eccentric-harmonic-traces-in-centered-coordinates.md) for the centering map and continuity of the trace in the arclength norms.
- [Taylor series of a holomorphic function on an open disc](../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/taylor-series-on-open-disc.md) and [Hardy-space point evaluation as a Taylor series](../../../complex-analysis/analytic-function-spaces/hardy-space/hardy-eval-eq-tsum.md) for the analytic extensions.
- [Fourier Hilbert basis on a circle](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/basis.md) for the nonnegative modes.
- [Operator norm of a diagonal operator](../../integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md) and [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md) for the optimal error.
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md) for comparison of the two targets.

## Expansion

For the inverse centering map $\psi(w)=(w+p)/(1+pw)$, distinguish the arclength changes for $\psi(w)$ and $\psi(qw)$ on $|w|=1$. Use an analytic square root of $\psi'$ in the Hardy spaces and track the two circumferences separately. Compare the resulting dilation on nonnegative Fourier modes with the original restriction.

## Sources

The normalized Hardy trace formula is derived here. For the disk Poisson formula: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021, §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229 (not read; unverified).
