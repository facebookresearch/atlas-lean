# Focusing of null geodesic congruences

**Theorem.** In an $n$-dimensional spacetime satisfying the null energy condition, along a geodesic of a twist-free null geodesic congruence whose expansion is $\theta_0 < 0$ at affine parameter $\lambda_0$, the expansion cannot stay finite beyond parameter $\lambda_0 + (n-2)/|\theta_0|$. Then a caustic forms at or before that parameter if the geodesic extends that far.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian manifold of dimension $n \ge 3$ with $R_{ab} k^a k^b \ge 0$ for every null vector $k$ (null energy condition). Let $k^a$ be the affinely parametrized tangent field of a smooth congruence of null geodesics with zero twist (for instance the null normals of a spacelike codimension-two surface), with expansion $\theta$ and shear $\sigma_{ab}$ defined on the $(n-2)$-dimensional screen space.

1. (Raychaudhuri) Along each geodesic of the congruence,

    $$
    \frac{d\theta}{d\lambda} = -\frac{\theta^2}{n-2} - \sigma_{ab}\sigma^{ab} - R_{ab} k^a k^b \le -\frac{\theta^2}{n-2}.
    $$

2. If $\theta$ is finite on $[\lambda_0, \lambda_1)$ along such a geodesic and $\theta(\lambda_0) = \theta_0 < 0$, then $\lambda_1 - \lambda_0 \le (n-2)/|\theta_0|$, and $\theta \to -\infty$ as $\lambda \to \lambda_1$ when $\lambda_1$ is the largest such parameter and the geodesic is defined at $\lambda_1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node is to be broken down. Its statement needs pages for: time-oriented Lorentzian manifolds; the Ricci tensor of a Lorentzian metric and the null energy condition; smooth congruences of null geodesics with their screen space, expansion, shear and twist; and the Raychaudhuri equation for such congruences. Once those exist, the comparison argument below proves part 2.

The shear term is nonnegative because $\sigma_{ab}$ is a real symmetric tensor on a spacelike screen. Since $\theta' \le 0$, $\theta$ stays negative after $\lambda_0$, and $\tfrac{d}{d\lambda}(1/\theta) = -\theta'/\theta^2 \ge 1/(n-2)$ gives $1/\theta(\lambda) \ge 1/\theta_0 + (\lambda - \lambda_0)/(n-2)$; the left side is negative, so $\lambda - \lambda_0 < (n-2)/|\theta_0|$. For the null normals of a surface, the divergence of $\theta$ marks a focal point of the surface along that geodesic. This is the step of the [Penrose singularity theorem](penrose-singularity-theorem.md) that uses curvature. The twist term, absent here, would enter with the opposite sign.

## Sources

- A. Raychaudhuri, "Relativistic cosmology. I", Physical Review 98 (1955), 1123–1126. https://doi.org/10.1103/PhysRev.98.1123
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973, Chapter 4. https://doi.org/10.1017/CBO9780511524646
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Chapter 9. https://doi.org/10.7208/chicago/9780226870373.001.0001
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.4 (the null Raychaudhuri equation in $D$ dimensions and focusing). https://doi.org/10.1103/RevModPhys.92.045004
