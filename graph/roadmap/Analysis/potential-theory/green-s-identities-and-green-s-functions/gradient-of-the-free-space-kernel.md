# Gradient of the free-space fundamental solution

Let $\Phi$ be the free-space fundamental solution of $-\Delta$ on $\mathbb R^n$, $n\ge1$, with the logarithmic normalization in dimension two. If $s_{n-1}$ is the area of the unit sphere, then at every $z\ne0$,

$$
\nabla\Phi(z)=-\frac{z}{s_{n-1}|z|^n}.
$$

## Depends on

- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)

## Proof depends on

- [Derivatives and integrals of power laws](../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): the derivative of $r^{2-n}$ for $r>0$ and $n\ne2$.
- [Derivative of the logarithm of absolute value on each half-line](../../ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md): the derivative of $\log r$ for $r>0$.
- [Fréchet derivative under a constant scalar action](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/constant-action.md): differentiation under multiplication by a constant.
- [Derivative of the norm in a real space applied to a vector](../../hilbert-spaces/derivatives-of-the-norm/fderiv-norm-apply-real.md)
- [The chain rule for gradients](../../real-functions/multivariable-calculus/gradient/gradient-comp.md)

## Expansion

The normalized derivatives of the radial profile $F$ defined by $\Phi(z)=F(|z|)$, at each $r>0$:

- Linear profile ($n=1$): $F'(r)=-1/2$ with $s_0=2$.
- Logarithmic profile ($n=2$): $F'(r)=-1/(2\pi r)$ with $s_1=2\pi$.
- Power profile ($n\ge3$): $F'(r)=-1/(s_{n-1}r^{n-1})$.

## Sources

- The gradient formula is derived here from the definition and normalizations on the linked fundamental-solution page; the proof is in the pull-request description.
- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego, June 9, 2003, Chapter 43, Notation 43.3, p. 898, and equations (43.6)–(43.7), p. 899 (not read; unverified).
