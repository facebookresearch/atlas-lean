# Localized heat-kernel representation of a classical solution

Let $U\subseteq\mathbb R^n$ be open, $T>0$ and $U_T=U\times(0,T]$. Suppose $u:U_T\to\mathbb R$ has continuous spatial derivatives through order two and a continuous first time derivative, with $\partial_s u=\Delta_y u$ on $U_T$. Fix [backward cylinders $Q_\rho$ and a cutoff $\eta$](cutoffs-on-backward-heat-cylinders.md) with $Q_r\subseteq U_T$, and put $v=\eta u$ on $Q_r$.

For $(x,t)\in Q_{r/2}$ and $(y,s)\in Q_r$ with $s<t$, let $G_{x,t}(y,s)=\Phi(t-s,x-y)$, where $\Phi$ is the heat kernel of diffusivity one, time argument first. Define

$$
K_\eta(x,t;y,s)=
G_{x,t}(\partial_s\eta-\Delta_y\eta)
+2\sum_{j=1}^n\partial_{y_j}\!\left(G_{x,t}\,\partial_{y_j}\eta\right),
$$

with all factors on the right evaluated at $(y,s)$. Set $K_\eta(x,t;y,s)=0$ for $s\ge t$.

Then for every $(x,t)\in Q_{r/2}$,

$$
u(x,t)=v(x,t)=\int_{Q_r}K_\eta(x,t;y,s)\,u(y,s)\,dy\,ds.
$$

The kernel and all its derivatives in $(x,t)$ are continuous on $Q_{r/2}\times Q_r$, including at $s=t$, with boundary derivatives understood by continuous extension.

## Depends on

- [Cutoffs on backward heat cylinders](cutoffs-on-backward-heat-cylinders.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative](../../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Duhamel formula for a heat solution multiplied by a cutoff](duhamel-formula-for-a-cutoff-heat-solution.md)
- [Spatial integration by parts in the heat cutoff term](integration-by-parts-in-the-heat-cutoff-term.md)
- [A power is bounded by a multiple of an exponential](../../../../inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/exists-nat-pow-le-mul-exp.md): for the Gaussian at nonzero spatial separation as $s$ approaches $t$ from below.
- [Regularity of convolution with a compactly supported right factor](../../../../potential-theory/regularity-of-harmonic-functions/regularity-of-convolution-with-a-compactly-supported-right-factor.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): for the heat equation of the smooth approximations.
- [Shrinking normalised bumps recover a continuous function](../../../../calculus-in-normed-spaces/smooth-maps/approximation-by-convolution-with-smooth-bumps/shrinking-normalised-bumps-recover-a-continuous.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), [*Parabolic Partial Differential Equations*](https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=23), 23 June 2017, §1.1, pp. 6–7 (classical derivatives); §1.2, Definition 1.2.1, p. 8 (positive-time kernel); §1.6, proof of Theorem 1.6.1, p. 23 (integral against $f$, spatial integration by parts and final nonsingular representation by convolution), and proof of Theorem 1.6.2, p. 24 (derivatives in the evaluation variables).
