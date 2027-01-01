# Blaschke zeros from multicenter Jensen means

Let $B$ be a finite Blaschke product of degree $n$: $B(z)=\lambda z^{m_0}\prod_{a_j\ne0} b_{a_j}(z)$, where $|\lambda|=1$, $a_1,\dots,a_n\in\mathbb D$ are its zeros repeated by multiplicity, $m_0$ is the multiplicity at the origin, $b_a$ is the Blaschke factor at $a$, and the empty product is one. At a labeled center $c$ in the open unit disc $\mathbb D$, observe the radial record

$$J_c(r)=\frac1{2\pi}\int_0^{2\pi}\log\left|B\left(\frac{c+re^{it}}{1+\bar c re^{it}}\right)\right|\,dt,\qquad 0<r<1.$$

The average is uniform in the angle **after recentering the disc at $c$**. Except at $c=0$, this is not normalized Euclidean arclength on the image circle in the original coordinates. No angular Fourier coefficients, phase, or correspondence between zeros at different centers is observed. Isolated logarithmic singularities are taken in the integrable sense. Products differing by a unimodular factor are identified.

A hyperbolic geodesic of $\mathbb D$ is the part inside $\mathbb D$ of a diameter or of a circle orthogonal to the unit circle; reflection in it is the Euclidean reflection across that diameter, or the inversion in that circle. From any $n+1$ distinct centers on one known hyperbolic geodesic one recovers each zero up to reflection in that geodesic. More precisely, for each reflected pair one recovers its *total multiplicity*, and for each point on the geodesic its own multiplicity. Every splitting of each pair's total between its two members gives the same scans, even if the whole geodesic is observed. This is independent reflection for the individual zeros, not just an overall reflection of the product. The stated count of collinear centers is sufficient; it is not asserted minimal.

After these scans, **one adaptively chosen extra center identifies the product**. An arbitrary prescribed extra center off the geodesic need not do so, already for $n=2$. For $n=0$ the empty divisor is already unique modulo phase.

## Depends on

- [Blaschke products](blaschke-product.md)
- [Blaschke factors](blaschke-factor.md)

## Proof depends on

- [Jensen's formula](../../entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [The hyperboloid model of hyperbolic `n`-space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/hyperboloid-model/hyperboloid.md)
- [Images of plane circles and lines under Möbius transformations](../../mobius-transformations/mobius-transformations-map-circles-and-lines-to-circles-and-lines.md)
- [The Lagrange interpolant matches the function at the nodes](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant-at-node.md)

## Expansion

A good expansion links:

- the circle means of a finite Blaschke product: $J_c(r)=\sum_{j=1}^n\log\max(r,\delta(c,a_j))$, with $\delta(z,w)=|z-w|/|1-\bar wz|$ the pseudohyperbolic distance;
- the invariance of the pseudohyperbolic distance under automorphisms of $\mathbb D$;
- the hyperboloid coordinates of $\mathbb D$, $X(z)=(1+|z|^2,2\operatorname{Re}z,2\operatorname{Im}z)/(1-|z|^2)$, and the identity $X_0(z)X_0(w)-X_1(z)X_1(w)-X_2(z)X_2(w)=(1+\delta(z,w)^2)/(1-\delta(z,w)^2)$;
- a disc automorphism carrying a hyperbolic geodesic onto the real diameter and reflection in it to complex conjugation (the symmetry principle for Möbius transformations);
- unique factorisation in the polynomial ring $\mathbb R[u,T]$.

## Sources

- The main result is derived here.
