# Fuchsian groups and Dirichlet fundamental polygons

A Fuchsian group is a discrete subgroup $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$ (identified with $\mathrm{Isom}^+(\mathbb{H}^2)$); its action on the hyperbolic plane $\mathbb{H}^2$ by Möbius transformations is properly discontinuous, and every point $p \in \mathbb{H}^2$ with trivial stabilizer determines a convex Dirichlet fundamental polygon $D_p(\Gamma)$.

Let $\mathrm{PSL}_2(\mathbb{R}) = \mathrm{SL}_2(\mathbb{R}) / \{\pm I\}$ act on the upper half-plane $\mathbb{H}^2 = \{z \in \mathbb{C} : \operatorname{Im}(z) > 0\}$ by orientation-preserving hyperbolic isometries $z \mapsto \frac{az + b}{cz + d}$.

**Definition (Fuchsian group and Dirichlet polygon — Katok, Chapters 2–3).**

1. A **Fuchsian group** is a discrete subgroup $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$ (equivalently, a subgroup acting properly discontinuously on $\mathbb{H}^2$; Katok, Theorem 2.2.6).
2. Each nontrivial element $\gamma = \pm A \in \Gamma$ is classified by $|\operatorname{tr}(A)|$:
    - **elliptic** ($|\operatorname{tr}(A)| < 2$, unique fixed point in $\mathbb{H}^2$, finite order);
    - **parabolic** ($|\operatorname{tr}(A)| = 2$, unique fixed point on $\partial \mathbb{H}^2 = \mathbb{R} \cup \{\infty\}$);
    - **hyperbolic** ($|\operatorname{tr}(A)| > 2$, two fixed points on $\partial \mathbb{H}^2$ joined by an invariant geodesic axis).
3. For any basepoint $p \in \mathbb{H}^2$ with trivial stabilizer $\operatorname{Stab}_\Gamma(p) = \{1\}$, the **Dirichlet fundamental polygon** centered at $p$ is the hyperbolically convex closed set

    $$
    D_p(\Gamma) = \bigl\{z \in \mathbb{H}^2 : d_{\mathbb{H}^2}(z, p) \le d_{\mathbb{H}^2}(z, \gamma(p)) \text{ for all } \gamma \in \Gamma\bigr\}.
    $$

    Its translates $\gamma(D_p(\Gamma))$ tile $\mathbb{H}^2$ with pairwise disjoint interiors and locally finite overlaps; $\Gamma$ is a lattice in $\mathrm{PSL}_2(\mathbb{R})$ if and only if $D_p(\Gamma)$ has finite hyperbolic area, in which case $D_p(\Gamma)$ has finitely many geodesic sides (**Siegel's geometric finiteness theorem**, Katok, Theorem 4.1.1).

## Depends on

- [Subgroup](../../../group-basics/subgroup.md)
- [Properness and proper discontinuity of group actions](../../../../Topology/topological-groups/proper-and-properly-discontinuous-group-actions/proper-smul-iff-exists-subseq-tendsto.md)
- [Ideal Polygon](../../../../Geometry/metric-geometry/hyperbolic-metric-and-area-on-the-upper-half-pla/ideal-polygon.md)

## Proof depends on

None.

## Sources

- Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago Press, 1992, ISBN 978-0-226-42583-2, Chapters 2–4 (Theorems 2.2.6, 3.2.2, and 4.1.1).
- Alan F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91, Springer, 1983, [DOI 10.1007/978-1-4612-1146-4](https://doi.org/10.1007/978-1-4612-1146-4), Chapter 9.
