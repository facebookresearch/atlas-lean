# Agarwal–Matoušek–Sharir semialgebraic range searching

Linear-size structures built from polynomial partitions answer range queries with constant-complexity semialgebraic ranges in time n^(1−1/d+ε) for points in a generic position, or n^(1−1/d) polylog n for arbitrary points at a higher preprocessing cost.

**Theorem (Agarwal, Matoušek and Sharir, 2013).** Fix integers $d \ge 2$, $\Delta, s \ge 1$ and a real $\varepsilon > 0$. Let $\Gamma_{d,\Delta,s}$ be the family of subsets of $\mathbb{R}^d$ obtained by Boolean operations from at most $s$ sets $\{x : g(x) \ge 0\}$ with $g$ a real polynomial of degree at most $\Delta$. Points carry weights in a commutative semigroup $(\mathcal{G}, +)$ whose operation takes constant time; a query range $\gamma$ must be answered by $\sum_{p \in P \cap \gamma} w(p)$, or by a distinguished symbol meaning *empty* when $P \cap \gamma = \emptyset$ (a semigroup need not have an identity). Computation is in the real RAM; the preprocessing is randomized, while queries are answered deterministically with worst-case time bounds. A set $P \subset \mathbb{R}^d$ is in *$D$-general position* if no $k = \binom{D+d}{d}$ of its points lie in the zero set of a nonzero polynomial of degree at most $D$. For $n$-point sets $P$, $n \ge 2$:

(i) (Theorem 1.2) There is $D_0 = D_0(d, \Delta, \varepsilon)$ such that if $P$ is in $D_0$-general position, $\Gamma_{d,\Delta,s}$-range searching on $P$ has a structure with $O(n)$ storage, $O(n \log n)$ expected preprocessing time and $O(n^{1-1/d+\varepsilon})$ query time.

(ii) (Theorem 1.4) For arbitrary $P$ there is a structure with $O(n)$ storage, $O(n^{1+\varepsilon})$ expected preprocessing time and $O(n^{1-1/d}\log^B n)$ query time, where $B$ depends on $d, \Delta, s, \varepsilon$.

These are two different trade-offs; neither the preprocessing bound of (i) nor its genericity-free use is available together with the query bound of (ii). Perturbing an arbitrary $P$ into $D_0$-general position and applying (i) gives only a *boundary-fuzzy* structure (Corollary 1.3), in which points on the boundary of the query range may or may not be counted. Reporting queries take the counting time plus time linear in the output size.

## Expansion

Polynomial partitioning: for $1 < r \le n$ an $r$-partitioning polynomial $f$ of degree $O(r^{1/d})$ exists, so that each connected component of $\mathbb{R}^d \setminus Z(f)$ contains at most $n/r$ points (Guth–Katz, via the Stone–Tukey polynomial ham sandwich theorem applied through the Veronese map); Theorem 1.1 computes one in $O(nr + r^3)$ expected time by a randomized construction. The number of components (cells) is $O(r)$ by Warren-type bounds. A query range $\gamma \in \Gamma_{d,\Delta,s}$ can meet all of them, so cells are classified relative to $\gamma$ as in Section 4 of the source: $\gamma$ *crosses* a cell if the cell is neither contained in $\gamma$ nor disjoint from it. If $\gamma$ crosses a cell, so does one of its defining single-inequality ranges $\{g_j \ge 0\}$. A range with $g_j$ constant, in particular $g_j \equiv 0$, which gives all of $\mathbb{R}^d$, crosses no cell, so constant predicates are simplified away before the cells are inspected, and a nonconstant $g_j$ can cross only cells that meet its zero set $Z(g_j)$. Note that a test of the form "the cell meets some $Z(g_j)$" would be wrong without this simplification, since $Z(0) = \mathbb{R}^d$ meets every cell. Applying the Barone–Basu bound to the variety $Z(g_j)$ of dimension at most $d - 1$ gives Lemma 4.3: the crossing number is at most $C s \Delta D^{d-1}$ for a partitioning polynomial of degree $D \ge \Delta$, that is $O(r^{1-1/d})$ for $D = O(r^{1/d})$. The same convention is used in the recursive structures on zero sets in (ii) (Sections 6–7): on the current algebraic patch, a defining polynomial that vanishes identically there has constant sign and is treated as a constant predicate, and only polynomials not vanishing identically on the patch count toward crossings of its cells. Each node of the structure stores, for each of its cells, the semigroup sum of the weights of the points in that cell (or the empty symbol); a cell contained in $\gamma$ contributes its stored sum in constant time without recursion, a cell disjoint from $\gamma$ is skipped, and only crossed cells are searched recursively.

For (i), take $r$ a large constant and recurse into the cells; $D_0$-general position guarantees that only $O(1)$ points lie on $Z(f)$, which are stored explicitly, and the recursion over crossed cells $Q(n) = O(r^{1-1/d}) Q(n/r) + O(r)$, the additive term paying for testing the cells and adding the stored sums of contained cells, gives $n^{1-1/d+\varepsilon}$. For (ii), $r$ is a small power of $n$, the points on $Z(f)$ are handled by an auxiliary recursive structure on the zero set of dimension one lower (Section 6), and the resulting large fan-out partition tree (Section 7) gives the polylogarithmic overhead and the $n^{1+\varepsilon}$ preprocessing.

Key unstated prerequisites needed before this node is ready for formalization:

- The Guth–Katz polynomial partitioning theorem and its randomized construction
- Bounds on connected components of semialgebraic sets (Milnor–Thom, Warren) and the Barone–Basu bound on cells crossed by a constant-degree surface
- Recursion on the zero set of the partitioning polynomial
- The polynomial ham sandwich theorem via the Veronese map

## Depends on

- [Connected components of a basic semialgebraic set](../../convex-hull-algorithms/connected-components-of-a-basic-semialgebraic-set.md)

## Proof depends on

- [Connected components of a basic semialgebraic set](../../convex-hull-algorithms/connected-components-of-a-basic-semialgebraic-set.md)
- [Ham sandwich theorem](../../../../Topology/algebraic-topology/fixed-points-antipodal-maps/ham-sandwich.md)

## Sources

- P. K. Agarwal, J. Matoušek and M. Sharir, "On range searching with semialgebraic sets. II", *SIAM Journal on Computing* 42(6) (2013), 2039–2062, [https://doi.org/10.1137/120890855](https://doi.org/10.1137/120890855) (Theorem 1.1, Theorem 1.2, Corollary 1.3 and Theorem 1.4; Sections 5–7).
