# Focusing of null geodesic congruences

**Theorem.** In an $n$-dimensional spacetime satisfying the null convergence condition, along a geodesic of a twist-free null geodesic congruence whose expansion is $\theta_0 < 0$ at affine parameter $\lambda_0$, the expansion cannot stay finite beyond parameter $\lambda_0 + (n-2)/|\theta_0|$. For the null normals of a spacelike codimension-two surface, this divergence marks a focal point of the surface, reached at or before that parameter if the geodesic extends that far.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian manifold of dimension $n \ge 3$ with $R_{ab} k^a k^b \ge 0$ for every null vector $k$ (the null convergence condition; under the Einstein equations, with or without a cosmological constant, it is equivalent to the null energy condition $T_{ab} k^a k^b \ge 0$). Let $k^a$ be the affinely parametrized tangent field of a smooth congruence of null geodesics with zero twist (for instance the null normals of a spacelike codimension-two surface), with expansion $\theta$ and shear $\sigma_{ab}$ defined on the $(n-2)$-dimensional screen space.

1. Along each geodesic, the null Raychaudhuri identity, decomposed into expansion and shear on the screen, reads

    $$
    \frac{d\theta}{d\lambda} = -\frac{\theta^2}{n-2} - \sigma_{ab}\sigma^{ab} - R_{ab} k^a k^b \le -\frac{\theta^2}{n-2}.
    $$

2. If $\theta$ is finite on $[\lambda_0, \lambda_1)$ along such a geodesic and $\theta(\lambda_0) = \theta_0 < 0$, then $\lambda_1 - \lambda_0 \le (n-2)/|\theta_0|$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence-condition.md)
- [Null Weingarten map, expansion and shear](null-weingarten-map-expansion-and-shear.md)
- [Focal points of a spacelike submanifold of codimension two](focal-points-of-a-spacelike-submanifold-of-codimension-two.md)

## Proof depends on

- [Null Raychaudhuri equation](null-raychaudhuri-equation.md)
- [Smooth null hypersurface before the first focal point](smooth-null-hypersurface-before-the-first-focal-point.md)

## Expansion

This node is to be broken down. Part 1 is the trace of the [null Raychaudhuri equation](null-raychaudhuri-equation.md) for the generators of a null hypersurface, which form a twist-free congruence, with the shear term dropped and the [null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence-condition.md) applied. Part 2 is the comparison argument below, which a good expansion states as a lemma about real functions on a page of its own. The sentence on focal points is the contrapositive of [the smooth null hypersurface before the first focal point](smooth-null-hypersurface-before-the-first-focal-point.md): before a focal point, the null normals sweep out a smooth null hypersurface whose expansion stays finite.

Part 1 for the null normals of a surface is Witten's eq. (5.11). For a general twist-free congruence it follows from the form $d\theta/d\lambda = -S_{ab} S^{ab} - R_{ab} k^a k^b$ given by Senovilla and Garfinkle, where $S_{ab} = \nabla_{(a} k_{b)}$: since $S_{ab} k^b = 0$, only the screen components of $S_{ab}$ enter, and splitting them into trace and trace-free parts gives $\theta^2/(n-2) + \sigma_{ab}\sigma^{ab}$. The shear term is nonnegative because $\sigma_{ab}$ is a real symmetric tensor on a spacelike screen. Since $\theta' \le 0$, $\theta$ stays negative after $\lambda_0$, and $\tfrac{d}{d\lambda}(1/\theta) = -\theta'/\theta^2 \ge 1/(n-2)$ gives $1/\theta(\lambda) \ge 1/\theta_0 + (\lambda - \lambda_0)/(n-2)$; the left side is negative, so $\lambda - \lambda_0 < (n-2)/|\theta_0|$. For the null normals of a surface, the divergence of $\theta$ marks a focal point of the surface along that geodesic. This is the step of the [Penrose singularity theorem](penrose-singularity-theorem.md) that uses curvature. The twist term, absent here, would enter with the opposite sign.

## Sources

- A. Raychaudhuri, "Relativistic cosmology. I", Physical Review 98 (1955), 1123–1126. https://doi.org/10.1103/PhysRev.98.1123
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973, Chapter 4. https://doi.org/10.1017/CBO9780511524646
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Chapter 9. https://doi.org/10.7208/chicago/9780226870373.001.0001
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.4, eqs. (5.11)–(5.15) (the null Raychaudhuri equation in $D$ dimensions for the null normals of a codimension-two surface, and the focusing bound $(D-2)/w$). https://doi.org/10.1103/RevModPhys.92.045004
- J. M. M. Senovilla and D. Garfinkle, "The 1965 Penrose singularity theorem", Classical and Quantum Gravity 32 (2015), 124008; arXiv:1410.5226v2, Section 3, eqs. (4)–(6) (the Raychaudhuri equation for a hypersurface-orthogonal geodesic null field, and the name null convergence condition for (6) on null vectors). https://doi.org/10.1088/0264-9381/32/12/124008
