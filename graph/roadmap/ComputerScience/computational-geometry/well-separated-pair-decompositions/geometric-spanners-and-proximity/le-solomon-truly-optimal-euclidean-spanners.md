# Le–Solomon truly optimal Euclidean spanners

Le and Solomon show that some n-point sets force every (1 + epsilon)-spanner without Steiner points to have n times epsilon^(1 - d) edges and lightness epsilon^(-d), and that the greedy spanner has lightness O(epsilon^(-d) log(1/epsilon)), optimal up to the logarithm.

**Theorem (Le and Solomon, 2019).** Let $d \ge 2$ be fixed. For a finite set $P \subset \mathbb{R}^d$ with $|P| \ge 2$, a *$(1 + \varepsilon)$-spanner* of $P$ is a graph whose vertex set is exactly $P$ (no Steiner points), with edges weighted by Euclidean length, in which any $u, v \in P$ are joined by a path of length at most $(1 + \varepsilon)\|u - v\|$; its *lightness* is its total edge length divided by the length of a Euclidean minimum spanning tree of $P$. There are constants $a_d \ge 1$, $0 < b_d < 1$ and $c_d, C_d > 0$, depending only on $d$, such that: (i) (Theorem 1.1) for every integer $n \ge 2$ and every $\varepsilon$ with $a_d\, n^{-1/(d-1)} \le \varepsilon \le b_d$ there is a set $P$ of $n$ distinct points in $\mathbb{R}^d$ such that every $(1 + \varepsilon)$-spanner of $P$ has at least $c_d\, n\, \varepsilon^{1-d}$ edges and lightness at least $c_d\, \varepsilon^{-d}$; (ii) (Theorem 1.2) for every $0 < \varepsilon \le b_d$ and every finite $P \subset \mathbb{R}^d$ with $|P| \ge 2$, the greedy $(1 + \varepsilon)$-spanner of $P$ has lightness at most $C_d\, \varepsilon^{-d} \log(1/\varepsilon)$.

In the paper, Theorem 1.1 is stated for $\varepsilon = \Omega(n^{-1/(d-1)})$ under the standing assumption $\varepsilon \ll 1$, and Theorem 1.2 as lightness $\tilde{O}(\varepsilon^{-d})$, with the explicit bound $O(\varepsilon^{-d} \log(1/\varepsilon))$ given right after it; (i) and (ii) name the implicit constants. The lower bounds concern spanners without Steiner points; the same paper shows that Steiner points can reduce the number of edges (in the plane to $\tilde{O}(n/\sqrt{\varepsilon})$). Since the greedy $(1 + \varepsilon)$-spanner has $O(\varepsilon^{1-d} n)$ edges, (i) shows that its size is optimal and (ii) that its lightness is optimal up to the factor $\log(1/\varepsilon)$; the number of edges depends on $\varepsilon$ through $\varepsilon^{1-d}$, the lightness through $\varepsilon^{-d}$.

## Expansion

*Lower bound.* Let $Q$ be a maximum set of unit vectors with pairwise angles at least $2\pi\varepsilon$ (a spherical code), so $|Q| = \Theta(\varepsilon^{1-d})$. For $x, y \in Q$ with $\|x - y\| = \Omega(1)$ and any $z \in Q \setminus \{x, y\}$ one has $\|x - z\| + \|z - y\| \ge (1 + c\varepsilon)\|x - y\|$ (Claim 3.1, an estimate on the triangle $xyz$ using $\cos\alpha \le 1 - \alpha^2/3$), so after rescaling $\varepsilon$ by a constant every spanner contains all the $\Omega(|Q|^2)$ pairs at distance $\Omega(1)$, of total weight $\Omega(|Q|^2)$, while the minimum spanning tree of $Q$ has weight $O(\varepsilon |Q|)$. For $n$ points take $\lfloor n/|Q| \rfloor \ge 1$ copies of $Q$ (this needs $n \ge |Q|$, i.e. $\varepsilon \ge a_d n^{-1/(d-1)}$) on unit spheres centred along a line at mutual distance at least $3$, so that no short path between two points of one copy leaves it, and place the fewer than $|Q|$ remaining points on a short segment far from all copies; the minimum spanning tree grows by $O(1)$ per copy and the counts add up to $\Omega(n\varepsilon^{1-d})$ edges and lightness $\Omega(\varepsilon^{-d})$.

*Upper bound.* Following the clustering framework of Borradaile, Le and Wulff-Nilsen, edges of the greedy spanner are grouped into $O(\log(1/\varepsilon))$ classes of lengths within a factor $1 + \delta$ of each other at geometrically growing scales; for each class a hierarchical clustering with a credit argument shows total weight $O(\varepsilon^{-d})$ times the minimum spanning tree (Lemma 6.3). The two savings over the naive $\varepsilon^{-(d+2)}$ come from showing that a cluster has neighbours in at most $O(\varepsilon^{1-d})$ cones, by the cycle property of greedy edges, and that most clusters retain a constant fraction of their credit. Edges shorter than the average minimum spanning tree edge length divided by $\varepsilon$ are paid for by the edge bound $O(\varepsilon^{1-d} n)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Spherical codes and their size in terms of the minimum angle
- The greedy spanner and the cycle property of its edges
- Hierarchical clustering and credit arguments for light spanners
- Lightness and sparsity of geometric spanners

## Depends on

- [Geometric spanner](../geometric-spanner.md)

## Proof depends on

- [Geometric spanner](../geometric-spanner.md)

## Sources

- H. Le and S. Solomon, "Truly optimal Euclidean spanners", *Proceedings of the 60th IEEE Symposium on Foundations of Computer Science* (FOCS 2019), 1078–1100, [https://doi.org/10.1109/focs.2019.00069](https://doi.org/10.1109/focs.2019.00069) (Theorems 1.1 and 1.2; Section 3 (lower bounds) and Section 6 (Lemma 6.3)).
