# One heat snapshot of a point source on a flat torus

On a known flat torus of dimension $d\ge1$, fix an observation time $T>0$. At a single stationary point $z$ a source injects heat with age measure $\mu$ on $[0,T]$: age $s$ means an injection at time $T-s$. There is no other initial heat or forcing. The diffusion coefficient and spatial coordinates are known. Observe the **whole final spatial measure**, so an atom of $\mu$ at age zero is allowed; no pointwise finiteness of the final temperature at $z$ is required. The forward record is $Y=\int_{[0,T]} S_s\delta_z\,d\mu(s)$, where $S_s$ is heat evolution and $S_0$ is the identity. In angular coordinates the torus is $\mathbb R^d/(2\pi\mathbb Z)^d$ with a constant metric. Its heat eigenvalues on the characters are $Q(k)=k^{\mathsf T}G k$, $k\in\mathbb Z^d$, for a known real symmetric positive definite $G$ incorporating the diffusivity.

- If $d\ge2$, one such record determines every finite signed real history for a fixed source point. This holds for **every** flat metric, including nonrectangular tori and forms with irrational coefficients.
- On a circle, for every nonempty open age interval inside $(0,T)$ there are two distinct nonnegative smooth histories compactly supported there giving the same entire spatial record at the same source point. They can both have mass one.
- In every dimension a nonzero **nonnegative** history determines the source location as well. In $d\ge2$ this gives simultaneous identification of the point and its history. The zero history gives no information about location. These are exact uniqueness statements, not stability under noise.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Proof depends on

- [Fourier coefficients on the torus](../../fourier-series/brezis-gallou-t-inequality-on-the-two-dimensiona/fourier-sobolev-optimization-on-the-two-dimensio/fourier-coefficient.md)
- [Jensen's formula](../../../complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Expansion

A good expansion links:

- the flat torus $\mathbb R^d/(2\pi\mathbb Z)^d$ with a constant metric and its heat evolution $S_s$ on finite measures, acting on the character $e^{ik\cdot x}$ by $e^{-sQ(k)}$;
- the Fourier coefficients of the record, $\widehat Y(k)=e^{-ik\cdot z}\int_{[0,T]}e^{-Q(k)s}\,d\mu(s)$, and the fact that the Fourier coefficients of a finite measure on the $d$-dimensional torus determine it;
- a bounded holomorphic function on the right half-plane vanishing at distinct real points $x\ge1$ with $\sum 1/x=\infty$ is zero (from Jensen's formula);
- the distinct positive values of a positive definite real binary quadratic form on $\mathbb Z^2$ have a divergent reciprocal sum;
- an infinite convolution product of measures $\delta_0-c_j\delta_{-h_j}$ with $0<c_j<1$ and $\sum_jc_j<\infty$ converges in total variation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the periodic Fourier conventions and orthogonality; §6.1.1, (6.1.5), printed p. 209, for the separated time decay, and §6.1.3(c), printed p. 212, for periodic endpoint conditions.
- The main result is derived here.
