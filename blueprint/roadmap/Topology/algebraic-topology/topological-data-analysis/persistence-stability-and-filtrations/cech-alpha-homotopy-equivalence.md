# Homotopy equivalence of ambient Čech and alpha filtrations

For every finite point set $P \subset \mathbb{R}^d$ and every scale $r \ge 0$, the geometric realizations of the alpha complex $\mathrm{Alpha}_r(P)$ and the ambient Čech complex $\check{C}^{\mathrm{amb}}_r(P)$ are homotopy equivalent to the union of closed balls $\bigcup_{p \in P} \bar{B}_{\mathbb{R}^d}(p, r)$, inducing isomorphic persistence modules.

Let $P \subset \mathbb{R}^d$ be a finite nonempty point set ($d \ge 1$). For every $r \ge 0$, the restricted Voronoi balls $R_r(p) = V_P(p) \cap \bar{B}_{\mathbb{R}^d}(p, r)$ ($p \in P$) are compact convex sets whose union equals the union of closed Euclidean balls:

$$\bigcup_{p \in P} R_r(p) = \bigcup_{p \in P} \bar{B}_{\mathbb{R}^d}(p, r).$$

Consequently, both $\mathcal{R}_r = (R_r(p))_{p \in P}$ and $\mathcal{B}_r = (\bar{B}_{\mathbb{R}^d}(p, r))_{p \in P}$ are finite compact convex covers of the same space $U_r(P) = \bigcup_{p \in P} \bar{B}_{\mathbb{R}^d}(p, r)$ with $R_r(p) \subseteq \bar{B}_{\mathbb{R}^d}(p, r)$ for all $p \in P$. By the [nerve theorem](nerve-theorem-for-open-good-covers.md) and the [persistent nerve lemma](persistent-nerve-lemma.md), for every $r \ge 0$ the natural inclusion $\mathrm{Alpha}_r(P) \hookrightarrow \check{C}^{\mathrm{amb}}_r(P)$ induces homotopy equivalences

$$|\mathrm{Alpha}_r(P)| \simeq U_r(P) \simeq |\check{C}^{\mathrm{amb}}_r(P)|$$

and an isomorphism of persistent homology modules $H_k(\mathrm{Alpha}_\bullet(P); \mathbb{F}) \cong H_k(\check{C}^{\mathrm{amb}}_\bullet(P); \mathbb{F})$ in every degree $k \ge 0$ over any field $\mathbb{F}$ (and in fact $\check{C}^{\mathrm{amb}}_r(P)$ collapses onto $\mathrm{Alpha}_r(P)$ via a discrete Morse gradient when $P$ is in general position, Bauer–Edelsbrunner 2017, Theorem 5.8).

## Depends on

- [Ambient Čech complex of a point set in Euclidean space](ambient-cech-complex.md)
- [Alpha complex and alpha filtration in Euclidean space](higher-dimensional-alpha-filtration.md)
- [Persistent nerve lemma](persistent-nerve-lemma.md)

## Proof depends on

- [Nerve theorem for open good covers](nerve-theorem-for-open-good-covers.md)
- [Nerve theorem for compact convex covers in R^d](nerve-theorem-for-compact-convex-covers-in-r-d.md)
- [Persistent nerve lemma](persistent-nerve-lemma.md)

## Sources

- U. Bauer and H. Edelsbrunner, [The Morse theory of Čech and Delaunay complexes](https://doi.org/10.1090/tran/6991), *Transactions of the American Mathematical Society* 369 (2017), 3741–3762, §5, Theorem 5.8.
- H. Edelsbrunner and J. L. Harer, [*Computational Topology: An Introduction*](https://doi.org/10.1090/mbk/069), American Mathematical Society, 2010, Chapter III, §III.4 (pp. 70–71).
