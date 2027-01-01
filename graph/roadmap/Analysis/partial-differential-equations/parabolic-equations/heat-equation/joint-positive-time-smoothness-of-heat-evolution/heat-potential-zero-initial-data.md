# The heat potential solves the forced equation with zero initial data

Let $n\ge 1$ be an integer and let $f$ be a real-valued function on $\mathbb R^n\times[0,\infty)$ that extends smoothly to an open neighborhood of this strip. Assume the closure in the strip of $\{(y,s):f(y,s)\ne 0\}$ is compact. Write $\Phi$ for the diffusivity-one heat kernel on $\mathbb R^n$. For $x\in\mathbb R^n$ and $t>0$, put

$$
w(x,t)=\int_0^t\!\int_{\mathbb R^n}\Phi(x-y,t-s)f(y,s)\,dy\,ds,
$$

where the integrals use Lebesgue measure and $0<s<t$. Setting $w(x,0)=0$ gives a continuous function on $\mathbb R^n\times[0,\infty)$ that is bounded on $\mathbb R^n\times[0,b]$ for every finite $b>0$. At positive times $w$ has continuous spatial derivatives through order two and a continuous first time derivative, and it satisfies $(\partial_t-\Delta_x)w=f$, where $\Delta_x=\sum_{j=1}^n\partial_{x_j}^2$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)

## Proof depends on

- [The heat kernel solves the heat equation](../heat-kernel-has-deriv-at-time-eq-laplaci.md)
- [The heat kernel is integrable](../integrable-heat-kernel.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), Parabolic Partial Differential Equations, lecture notes, version of 23 June 2017, §1.2, equation (1.2.10) and Theorem 1.2.5 with proof, pp. 10–12, specialized to smooth forcing; the Gaussian mass and initial-limit calculation are in Lemma 1.2.2 and the proof of Theorem 1.2.3, pp. 8–10. https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=11
