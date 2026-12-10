# Normalized Gaussian barrier on a Euclidean annulus

Let $n\ge 3$, $R>0$ and $\alpha>0$. Define $v$ on $\mathbb R^n$ by

$$
v(x)=c\big(e^{-\alpha |x|^2}-e^{-\alpha R^2}\big),
\qquad c=\frac{1}{e^{-\alpha R^2/4}-e^{-\alpha R^2}}.
$$

Then $v$ is twice continuously differentiable, $c>0$, and $v$ takes the value $1$ on $|x|=R/2$ and $0$ on $|x|=R$. Its derivative along the outward unit normal $\nu=x/R$ at $|x|=R$ is $-2c\alpha R e^{-\alpha R^2}<0$. Its Laplacian is

$$
\Delta v(x)=2c\alpha\big(2\alpha |x|^2-n\big)e^{-\alpha |x|^2}.
$$

For $\alpha\ge 2n/R^2$, the barrier is subharmonic on $R/2<|x|<R$.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Power series of the exponential function](../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Is Outward Unit Normal](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): with the Euclidean metric, $\Delta$ is the sum of the coordinate second derivatives; for a $C^2$ function, subharmonicity means $\Delta v\ge0$.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of the norm in a real space applied to a vector](../../hilbert-spaces/derivatives-of-the-norm/fderiv-norm-apply-real.md): the normal derivative on the outer sphere is the radial derivative.

## Expansion

Attach the polar-coordinate formula for the Laplacian of a radial function in arbitrary Euclidean dimension used in Hunter’s proof of Lemma 2.21, p. 30.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, revised June 18, 2014, §2.3.2, proof of Lemma 2.21, printed pp. 29–30: properties (1)–(4) on p. 29 and the exponential profile, normalization, outer derivative, Laplacian and choice of $\alpha$ on p. 30. For classical subharmonicity, see also Definition 2.4, printed p. 22.

## Related topics

- [Hopf's boundary-point lemma](../../partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md)
- [Radial harmonic function between two concentric spheres](radial-harmonic-function-on-a-concentric-annulus.md)
- [Laplacian of the heat kernel](../../partial-differential-equations/heat-equation/laplacian-heat-kernel.md)
