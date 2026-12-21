# Berkovich skeleton and strong deformation retraction for semistable curves

For a semistable model $\mathcal{X}$ of a smooth proper curve $X/K$, the skeleton $\Sigma(X, \mathcal{X}) \hookrightarrow X^{\mathrm{an}}$ is canonically isometric to the metric dual graph $\Gamma(\mathcal{X})$ and is a strong deformation retract of $X^{\mathrm{an}}$.

Let $(K, |\cdot|)$ be a complete algebraically closed nontrivially valued non-Archimedean field, and let $\mathcal{X}$ be a semistable model over $K^\circ$ of a smooth proper connected curve $X/K$. Define the **Berkovich skeleton** $\Sigma(X, \mathcal{X}) \subseteq X^{\mathrm{an}}$ as the union of the divisorial Type II points $x_v = \operatorname{red}_{\mathcal{X}}^{-1}(\eta_v)$ over all irreducible components $C_v$ of $\mathcal{X}_s$ together with the open annulus skeletons $\Sigma(\operatorname{red}_{\mathcal{X}}^{-1}(e))$ over all nodes $e$ of $\mathcal{X}_s$. Then:

1. (**Metric graph realization.**) $\Sigma(X, \mathcal{X})$ is a closed subset of $X^{\mathrm{an}}$ canonically isometric (with its induced hyperbolic metric) to the metric dual graph $\Gamma(\mathcal{X})$.
2. (**Ball complement.**) Every connected component of $X^{\mathrm{an}} \setminus \Sigma(X, \mathcal{X})$ is isomorphic to an open unit disk $B(0, 1)$ with a unique boundary point in $\Sigma(X, \mathcal{X})$.
3. (**Berkovich retraction.**) There is a canonical strong deformation retraction $\tau_{\mathcal{X}} : X^{\mathrm{an}} \to \Sigma(X, \mathcal{X})$ collapsing each connected component of $X^{\mathrm{an}} \setminus \Sigma(X, \mathcal{X})$ onto its unique boundary point (sending $\operatorname{red}_{\mathcal{X}}^{-1}(C_v^{\mathrm{sm}})$ to $x_v$, and restricting on each nodal annulus to its canonical radial retraction).

## Depends on

- [Dual intersection graph and edge lengths of a semistable model](dual-intersection-graph-and-edge-lengths.md)
- [Vertex-weighted metric graph (abstract Baker–Payne–Rabinoff skeleton)](metric-graph-and-vertex-weighted-skeleton.md)
- [Formal-fiber decomposition of a semistable Berkovich curve](semistable-decomposition-of-berkovich-curve.md)

## Proof depends on

- [Formal-fiber decomposition of a semistable Berkovich curve](semistable-decomposition-of-berkovich-curve.md)
- [Real tree structure and hyperbolic metric on the Berkovich projective line](../../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/real-tree-structure-of-berkovich-projective-line.md)

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 4.3, Theorem 4.3.1, pp. 78–82.
- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Theorem 4.13 and Corollary 4.17, pp. 86–88.
