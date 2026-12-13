# Guibas–Sharir–Sifrony bound on a single face of an arrangement of arcs

A single face of an arrangement of n Jordan arcs, each pair crossing at most s times, has complexity bounded by a Davenport–Schinzel function of order s plus two.

**Theorem (Guibas, Sharir and Sifrony, 1989).** Let $s \ge 0$ be fixed and let $\Gamma$ be a set of $n \ge 1$ Jordan arcs (subsets of the plane homeomorphic to $[0, 1]$) such that any two arcs meet in at most $s$ points. The *vertices* of the arrangement $\mathcal{A}(\Gamma)$ are the arc endpoints and the pairwise intersection points, its *edges* are the connected components of the arcs minus the vertices, and its *faces* are the connected components of $\mathbb{R}^2 \setminus \bigcup \Gamma$. There is a constant $C_s$ such that, for every face $f$, the number of vertices and edges of $\mathcal{A}(\Gamma)$ contained in the boundary of $f$ is at most $C_s\, \lambda_{s+2}(2n)$, where $\lambda_{s+2}(m)$ is the maximum length of an $(m, s + 2)$ Davenport–Schinzel sequence. In particular, a single face in an arrangement of $n$ line segments, any two of which meet in at most one point, has $O(n\, \alpha(n))$ vertices and edges.

## Expansion

The boundary of $f$ may have several connected components, for instance when $f$ is unbounded or has holes. An arc meeting the closure of $f$ contributes to only one boundary component, so the arcs split into disjoint groups of sizes $n_1, \dots, n_r$. Since $\sum_i \lambda_{s+2}(2n_i) \le \lambda_{s+2}(2n)$ by superadditivity, it suffices to treat one component, with its own $n_i$ arcs in place of $n$. Traverse it with $f$ on the left and record the sequence of *oriented arcs*: each arc $\gamma$ has two sides, $\gamma^+$ and $\gamma^-$, and the traversal crosses from one side to the other around each endpoint of $\gamma$ lying on $\partial f$. This includes endpoints of degree zero, where $\gamma$ ends in the interior of the closure of $f$. Cutting the circular sequence at a suitable point and merging repeated neighbours gives a sequence over the $2n$ oriented arcs with no two equal neighbours, up to $O(n)$ extra terms. A topological argument using the connectivity of $f$ and the at most $s$ crossings of two arcs shows that it contains no alternation of length $s + 4$. Hence its length is at most $\lambda_{s+2}(2n) + O(n) = O(\lambda_{s+2}(2n))$, since $\lambda_{s+2}(2n) \ge 2n$; for segments ($s = 1$) this is $O(n\, \alpha(n))$ by the order-three bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Jordan arcs and the face structure of their arrangements, including faces with several boundary components
- Superadditivity of $\lambda_s$, used to sum over boundary components
- Oriented arcs (two sides per arc) and the traversal of a boundary component around arc endpoints
- The topological alternation argument that bounds the boundary sequence by a Davenport–Schinzel sequence of order $s + 2$

## Depends on

- [Davenport–Schinzel sequence](davenport-schinzel-sequence.md)
- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)
- [Arrangement of lines](../arrangements-and-duality/arrangement-of-lines.md)

## Proof depends on

- [Davenport–Schinzel sequence](davenport-schinzel-sequence.md)
- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)
- [Arrangement of lines](../arrangements-and-duality/arrangement-of-lines.md)
- [Superadditivity of Davenport–Schinzel lengths](superadditivity-of-davenport-schinzel-lengths.md)

## Sources

- L. J. Guibas, M. Sharir and S. Sifrony, "On the general motion-planning problem with two degrees of freedom", *Discrete & Computational Geometry* 4 (1989), 491–521, [https://doi.org/10.1007/bf02187744](https://doi.org/10.1007/bf02187744) (single-face theorem).
