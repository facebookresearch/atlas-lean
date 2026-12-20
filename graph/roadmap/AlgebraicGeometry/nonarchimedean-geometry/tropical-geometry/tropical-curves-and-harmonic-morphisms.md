# Abstract tropical curves and harmonic morphisms

An abstract tropical curve is a metric graph with finitely many infinite rays, and a harmonic morphism $\varphi : \Gamma \to \Gamma'$ is a piecewise $\mathbb{Z}$-affine map whose edge expansion factors satisfy local degree balancing at every vertex.

An **abstract tropical curve** is a connected metric graph $\Gamma$ (possibly augmented by finitely many half-open unbounded rays $[0, \infty)$ representing punctures) together with a finitely supported vertex genus function $g : \Gamma \to \mathbb{Z}_{\ge 0}$.

Let $\varphi : \Gamma \to \Gamma'$ be a continuous map of abstract tropical curves that is piecewise affine with nonnegative integer expansion factor $d_e(\varphi) \in \mathbb{Z}_{\ge 0}$ on each edge $e$ of a suitable model of $\Gamma$ (with $d_e(\varphi) = 0$ precisely when $e$ is contracted to a point). The map $\varphi$ is **harmonic** if for every vertex $v \in \Gamma$ there is a local degree $d_v(\varphi) \in \mathbb{Z}_{\ge 0}$ (with $d_v(\varphi) \ge 1$ at every vertex for a **non-degenerate** / **finite** harmonic morphism) such that for every tangent direction $e' \in T_{\varphi(v)} \Gamma'$, the sum of expansion factors over tangent directions mapping to $e'$ equals $d_v(\varphi)$:

$$\sum_{\substack{e \in T_v \Gamma \\ d\varphi(e) = e'}} d_e(\varphi) = d_v(\varphi).$$

## Depends on

- [Vertex-weighted metric graph (abstract Baker–Payne–Rabinoff skeleton)](../formal-models-and-semistable-skeletons/skeletons-and-semistable-models/metric-graph-and-vertex-weighted-skeleton.md)
- [Weighted balanced polyhedral complex](weighted-balanced-polyhedral-complex.md)

## Proof depends on

None.

## Sources

- Matthew Baker and Serguei Norine, *Harmonic morphisms and hyperelliptic graphs*, International Mathematics Research Notices 2009, no. 15, 2914–2955 ([doi:10.1093/imrn/rnp037](https://doi.org/10.1093/imrn/rnp037)), Section 2, Definition 2.1, pp. 2919–2922.
- Grigory Mikhalkin, *Enumerative tropical algebraic geometry in $\mathbb{R}^2$*, Journal of the American Mathematical Society 18 (2005), no. 2, 313–377 ([doi:10.1090/S0894-0347-05-00477-7](https://doi.org/10.1090/S0894-0347-05-00477-7)), Section 2, pp. 320–325.
