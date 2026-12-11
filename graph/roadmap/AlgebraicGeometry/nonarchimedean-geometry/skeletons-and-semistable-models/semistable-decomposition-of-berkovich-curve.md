# Formal-fiber decomposition of a semistable Berkovich curve

For a semistable model $\mathcal{X}$ of a smooth proper curve $X/K$, the formal fiber over every smooth closed point of $\mathcal{X}_s$ is an open unit ball, and the formal fiber over each node $e$ is an open annulus of modulus $v(\varpi_e)$.

Let $(K, |\cdot|)$ be a complete algebraically closed nontrivially valued non-Archimedean field, let $X$ be a smooth proper connected curve over $K$, and let $\mathcal{X}$ be a semistable model of $X$ over $K^\circ$ with reduction map $\operatorname{red}_{\mathcal{X}} : X^{\mathrm{an}} \to \mathcal{X}_s$. Then:

1. (**Smooth points.**) For every smooth closed point $\bar{x} \in \mathcal{X}_s^{\mathrm{sm}}$, the formal fiber $\operatorname{red}_{\mathcal{X}}^{-1}(\bar{x})$ is isomorphic as a $K$-analytic space to the open unit disk $B(0, 1) = \{z \in \mathbb{A}_K^{1,\mathrm{an}} : |T|_z < 1\}$.
2. (**Nodes.**) For every singular closed point (node) $e \in \mathcal{X}_s$ with local thickness $\varpi_e \in K^{\circ\circ} \setminus \{0\}$, the formal fiber $\operatorname{red}_{\mathcal{X}}^{-1}(e)$ is isomorphic as a $K$-analytic space to the open annulus $A(|\varpi_e|, 1)$ of modulus $\operatorname{mod}(A) = v(\varpi_e) = -\log|\varpi_e| > 0$.
3. (**Generic points.**) For each irreducible component $C_v$ of $\mathcal{X}_s$ with generic point $\eta_v$, $\operatorname{red}_{\mathcal{X}}^{-1}(\eta_v) = \{x_v\}$ is a single Type II point of $X^{\mathrm{an}}$.

## Depends on

- [Non-Archimedean open annulus, modulus, and canonical skeleton](nonarchimedean-open-annulus-and-modulus.md)
- [Semistable model of a smooth algebraic curve](semistable-model-of-a-curve.md)
- [Dual intersection graph and edge lengths of a semistable model](dual-intersection-graph-and-edge-lengths.md)

## Proof depends on

- [Anticontinuity of the reduction map and divisorial Shilov points](anticontinuity-and-formal-fibers-of-reduction.md)
- [Non-Archimedean open annulus, modulus, and canonical skeleton](nonarchimedean-open-annulus-and-modulus.md)
- [Semistable model of a smooth algebraic curve](semistable-model-of-a-curve.md)

## Sources

- Siegfried Bosch and Werner Lütkebohmert, *Stable reduction and uniformization of abelian varieties I*, Mathematische Annalen 270 (1985), 349–379 ([doi:10.1007/BF01473432](https://doi.org/10.1007/BF01473432)), Proposition 2.2 and Proposition 2.3, pp. 354–357.
- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Theorem 4.11 and Section 4.9, pp. 85–87.
