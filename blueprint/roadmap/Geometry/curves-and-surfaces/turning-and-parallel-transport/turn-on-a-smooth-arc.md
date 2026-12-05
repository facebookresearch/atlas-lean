# Tangent angle in a parallel frame along a smooth arc

Let $\gamma:[a,b]\to S$, with $a<b$, be a smooth unit-speed arc on an oriented smooth embedded surface, and let $E$ be a unit parallel tangent field along it. Put $T=\gamma'$. Given any starting angle satisfying $T(a)=\cos\theta(a)E(a)+\sin\theta(a)JE(a)$, there is a continuous real angle $\theta$ along the arc with

$$T=\cos\theta\,E+\sin\theta\,JE,\qquad \theta'(s)=k_g(s)\quad(a<s<b).$$

Indeed, $JE=n\times E$ is also parallel: $n'\times E$ is normal since both factors are tangent, and $n\times E'=0$. The pair $(\langle T,E\rangle,\langle T,JE\rangle)$ is a smooth path in the unit circle. Subdivide the compact interval so that on each piece its image lies in an open semicircle. Smooth ordinary arguments there differ at a common endpoint by multiples of $2\pi$; choose the multiple successively to continue the prescribed starting angle. Locally different branches differ by a constant, so the lift is differentiable throughout the interior. Pair the derivative of the displayed frame expansion with $JT$: the two frame derivatives are normal, and the remaining terms give $k_g=\theta'$.

## Depends on

- [Orientation and positive quarter-turn of the tangent plane](../orientation-of-an-embedded-surface.md)
- [Geodesic curvature in the positive tangent direction](signed-geodesic-curvature.md)
- [Parallel tangent field](parallel-tangent-field.md)

## Sources

- Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, [v7, proof of Proposition 16.6, pp. 138–139 (with angle measured from the parallel field to the tangent)](https://arxiv.org/pdf/2012.11814v7#page=138).
