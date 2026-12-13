# Matoušek–Seidel–Welzl small ε-nets for disks and halfspaces

Every finite point set in three-space has an ε-net of size O(1/ε) with respect to closed halfspaces, and hence every finite planar point set has one for closed disks and halfplanes, avoiding the logarithmic factor of the general ε-net theorem.

**Theorem (Matoušek, Seidel and Welzl, 1990; Matoušek, 1992).** There is an absolute constant $C$ such that for every $0 < \varepsilon \le 1$: (i) every finite nonempty $X \subset \mathbb{R}^3$ has a subset $N$ with $|N| \le C/\varepsilon$ meeting every closed halfspace $h$ with $|h \cap X| \ge \varepsilon |X|$; (ii) every finite nonempty $X \subset \mathbb{R}^2$ has a subset $N$ with $|N| \le C/\varepsilon$ meeting every closed disk and every closed halfplane $D$ with $|D \cap X| \ge \varepsilon|X|$.

Nonemptiness is needed: for $X = \emptyset$ every range satisfies $|h \cap X| \ge \varepsilon|X|$ and no subset of $X$ meets it. The source's definition uses $|h \cap X| > \varepsilon|X|$; a net for parameter $\varepsilon/2$ in that sense is a net for $\varepsilon$ in the present sense, so the forms differ only in $C$. The bound is optimal up to $C$, since $\lfloor 1/\varepsilon \rfloor$ pairwise disjoint heavy ranges each need their own point.

## Expansion

Reduction of (ii) to (i). For the lift $u \mapsto u^\uparrow = (u_x, u_y, u_x^2 + u_y^2)$, a point $u$ lies in the closed disk with center $(a, b)$ and radius $\rho$ iff $u^\uparrow$ lies in the closed halfspace $z \le 2ax + 2by + \rho^2 - a^2 - b^2$, so a halfspace net of the lifted set is a disk net of $X$. A closed halfplane $\{\langle w, x \rangle \le t\}$, $|w| = 1$, has the same trace on the finite set $X$ as a sufficiently large closed disk: if every point outside has $\langle w, x \rangle \ge t + \eta$, take the disk of radius $\rho$ centered at $(t + \eta/2 - \rho) w$ with $\rho$ large.

Proof of (i) in the source. Lemma 2.1: if every finite set in convex position has a halfspace net of size $s(\varepsilon)$, every finite set has one of size $3s(\varepsilon) + 1$ (peel and use the hull). Lemma 2.2: for points in convex position, the halfspace ranges correspond to a family of pseudo-disks on a planar point set in non-degenerate position, giving size $t(\varepsilon) + 1$. Theorem 1: for a pseudo-disk family and $n$ planar points, set $\delta = \varepsilon/6$, build $O(1/\varepsilon)$ chains of points of size about $\delta n$ (corridors), take their extreme points into $N$, and show with Delaunay edges and a planar covering lemma (Lemma 4.3) that a pseudo-disk avoiding $N$ is covered by at most five regions each containing at most $\delta n$ points, hence contains fewer than $\varepsilon n$ points. The authors later corrected a gap in the proceedings version of this argument; independently, Matoušek's shallow cutting lemma for halfspaces in $\mathbb{R}^3$, which rests on the $O(nk^2)$ bound for the number of at-most-$k$-sets of $n$ points in $\mathbb{R}^3$, also yields $O(1/\varepsilon)$ nets for halfspaces in $\mathbb{R}^3$.

Key unstated prerequisites needed before this node is ready for formalization:

- The paraboloid lifting relating disks in the plane to lower halfspaces in three-space
- Pseudo-disk families and planar Delaunay graphs
- The convex-position reduction for halfspace ranges
- Alternative route: shallow cuttings and the $O(nk^2)$ bound on at-most-$k$-sets in three dimensions

## Depends on

- [ε-net and ε-sample of a range space](epsilon-net.md)

## Proof depends on

- [ε-net and ε-sample of a range space](epsilon-net.md)
- [The in-circle test as a lifted orientation test](../delaunay-triangulations/the-in-circle-test-as-a-lifted-orientation-test.md)
- [Delaunay triangles are the lower faces of the lifted points](../delaunay-triangulations/delaunay-triangles-are-lower-hull-facets-of-the-lifted-points.md)

## Sources

- J. Matoušek, R. Seidel and E. Welzl, "How to net a lot with little: small ε-nets for disks and halfspaces", *Proceedings of the Sixth Annual Symposium on Computational Geometry* (SCG 1990), ACM, 16–22, [https://doi.org/10.1145/98524.98530](https://doi.org/10.1145/98524.98530) (Theorems 1 and 2 with Lemmas 2.1–2.3, numbered as in the authors' revised version).
- J. Matoušek, "Reporting points in halfspaces", *Computational Geometry: Theory and Applications* 2(3) (1992), 169–186, [https://doi.org/10.1016/0925-7721(92)90006-E](https://doi.org/10.1016/0925-7721%2892%2990006-E) (shallow cutting lemma and its consequence for ε-nets of halfspaces in three dimensions).
- J. Pach and G. Tardos, "Tight lower bounds for the size of epsilon-nets", *Journal of the American Mathematical Society* 26(3) (2013), 645–658, [https://doi.org/10.1090/s0894-0347-2012-00759-0](https://doi.org/10.1090/s0894-0347-2012-00759-0) (Theorems 1–4 and Lemmas 2.1–2.3; the introduction restates the Komlós–Pach–Woeginger bounds and attributes Theorem A to Matoušek–Seidel–Welzl and Matoušek).
