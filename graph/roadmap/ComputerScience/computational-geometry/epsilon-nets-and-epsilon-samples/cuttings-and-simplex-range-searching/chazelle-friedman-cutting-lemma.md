# Chazelle–Friedman cutting lemma

For n hyperplanes in general position in fixed dimension d and any r up to n, space is covered by O(r^d) closed, possibly unbounded simplices with disjoint interiors, each interior meeting at most n/r hyperplanes; such a cutting is computable deterministically in polynomial time.

**Theorem (Chazelle and Friedman, 1990).** Fix $d \ge 1$. A *generalized simplex* in $\mathbb{R}^d$ is a closed set with nonempty interior that is the intersection of at most $d+1$ closed halfspaces ($\mathbb{R}^d$ itself, the empty intersection, is allowed). For a set $H$ of $n \ge 1$ hyperplanes and real $1 \le r \le n$, a *$(1/r)$-cutting* of $H$ is a finite family of generalized simplices with pairwise disjoint interiors and union $\mathbb{R}^d$ such that the interior of each meets at most $n/r$ hyperplanes of $H$. $H$ is in *general position* if every $d$ of its hyperplanes meet in exactly one point and no $d+1$ have a common point. There is a constant $C_d$ such that for every set $H$ of $n \ge 1$ hyperplanes in general position in $\mathbb{R}^d$ and every real $1 \le r \le n$, $H$ has a $(1/r)$-cutting with at most $C_d r^d$ generalized simplices. Such a cutting, together with the list of hyperplanes meeting each interior, can be computed by a deterministic algorithm whose running time is polynomial in $n$ for fixed $d$ (the source gives $O(r\, n^{d(d+3)/2 + 1})$), in the real RAM model with unit-cost exact arithmetic on the input coefficients and on the $O(\log n)$-bit numbers used to evaluate conditional probabilities.

A hyperplane meets the interior of a $d$-dimensional convex set exactly when it splits the set into two parts with nonempty interiors, so only proper crossings are counted; lower-dimensional faces lying in a hyperplane are not crossings. General position is the source's standing assumption; it remarks that removing it is routine but tedious, and that is not used here.

## Expansion

Source theorem (Theorem 14): for every integer $r$ larger than a constant there is a packing of relatively open simplices of all dimensions $0, \dots, d$, of total size $O(r^d)$, covering $\mathbb{R}^d$, each meeting at most $b\, n/r$ hyperplanes without being contained in them. The closures of its $d$-dimensional members are generalized simplices (the source handles unbounded cells by working in projective space) with disjoint interiors; their union is closed and contains the dense union of the open $d$-cells, so it is $\mathbb{R}^d$. Applying this with the integer $r' = \lceil b r \rceil$ gives the stated cutting when $r' \le n$; when $r > n/b$ the canonical triangulation of the whole arrangement ($O(n^d) = O(r^d)$ cells, none crossed) works, and for $r$ below the constant threshold one uses the cutting for that threshold.

Proof of Theorem 14. A universal triangulation scheme (Lemma 13, the canonical triangulation) assigns to every set of at most $d(d+3)/2$ hyperplanes a set of candidate simplices, so that for every sample $R \subseteq H$ the candidates of subsets of $R$ crossed by no hyperplane of $R$ triangulate the arrangement of $R$. This makes the conflict hypergraph (vertices: hyperplanes; edges: the hyperplanes crossing a candidate simplex) one of bounded vertex dependency. For a random $r$-sample, the expected number of simplices crossed by more than $t\, n/r$ hyperplanes decays exponentially in $t$ (Lemma 10); the method of conditional probabilities finds a deterministic sample with this property, and each overloaded simplex is refined by a second-level sample of its crossing hyperplanes (an $r$-blossom, Theorem 12), adding only $O(r^d)$ simplices overall.

Key unstated prerequisites needed before this node is ready for formalization:

- Random sampling: a random $r$-sample triangulated gives simplices crossed by $O((n/r)\log r)$ hyperplanes
- The exponential decay of the number of heavily crossed simplices in a random sample
- Canonical triangulations of hyperplane arrangements
- The method of conditional probabilities for derandomization

## Depends on

- [ε-net theorem](../epsilon-net-theorem.md)
- [A random sample of logarithmic size is an ε-net](../a-random-sample-of-logarithmic-size-is-an-epsilon-net.md)
- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)

## Proof depends on

- [ε-net theorem](../epsilon-net-theorem.md)
- [A random sample of logarithmic size is an ε-net](../a-random-sample-of-logarithmic-size-is-an-epsilon-net.md)
- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)
- [The method of conditional expectations on finite product spaces](../../../approximation-algorithms/semidefinite-rounding-for-two-variable-csps/method-of-conditional-expectations.md)

## Sources

- B. Chazelle and J. Friedman, "A deterministic view of random sampling and its use in geometry", *Combinatorica* 10(3) (1990), 229–249, [https://doi.org/10.1007/bf02122778](https://doi.org/10.1007/bf02122778) (Theorem 14 in Section 5, with Lemma 10, Theorem 12 and Lemma 13).
