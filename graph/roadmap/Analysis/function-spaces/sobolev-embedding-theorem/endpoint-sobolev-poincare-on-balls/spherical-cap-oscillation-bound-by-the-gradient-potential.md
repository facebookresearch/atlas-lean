# Spherical-cap oscillation bound by the gradient potential

**Lemma (Kinnunen, §5.3, proof of Lemma 5.22, pp. 133–134).** Let $n\ge2$, let $B=B(x,r)$ be an open ball in $\mathbb R^n$ with $r>0$, and let $u:\mathbb R^n\to\mathbb R$ be $C^1$. For $z\in B$ and $\rho>0$, set $S_\rho=B\cap\partial B(z,\rho)$. With $dS$ denoting Euclidean surface measure on the relevant sphere and $dw$ denoting Lebesgue measure, one has

$$
\int_{S_\rho}|u(y)-u(z)|\,dS(y)
\le \rho^{n-1}\int_{B\cap B(z,\rho)}\frac{|\nabla u(w)|}{|z-w|^{n-1}}\,dw.
$$

The norms are Euclidean; the value of the volume integrand at $w=z$ is immaterial.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Partial derivative](../partial-deriv.md)

## Proof depends on

- [Hadamard's lemma](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Proof

Integrate the directional derivative along the segment from $z$ to $y$ and use Cauchy–Schwarz. For $y\in S_\rho$, this bounds $|u(y)-u(z)|$ by $\rho\int_0^1|\nabla u(z+t(y-z))|\,dt$.

For $0<t\le1$, the change of variables $w=z+t(y-z)$ sends $S_\rho$ into $S_{t\rho}$: the distance from $z$ scales by $t$, and convexity keeps $w$ in $B$. Surface measure scales by $t^{n-1}$. Enlarging the image to all of $S_{t\rho}$ therefore gives the upper bound

$$
\rho\int_0^1 t^{1-n}\int_{S_{t\rho}}|\nabla u(w)|\,dS(w)\,dt
=\rho^{n-1}\int_0^\rho\int_{S_s}\frac{|\nabla u(w)|}{|z-w|^{n-1}}\,dS(w)\,ds,
$$

where $s=t\rho$ and $|z-w|=s$ on $S_s$. Polar integration about $z$ converts the last iterated integral into the integral over $B\cap B(z,\rho)$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.3, proof of Lemma 5.22, pp. 133–134](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=136).
