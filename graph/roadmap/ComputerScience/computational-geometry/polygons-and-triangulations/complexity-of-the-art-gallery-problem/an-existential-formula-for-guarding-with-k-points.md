# An existential formula for guarding a polygon with k points

**Lemma (Abrahamsen, Adamaszek and Miltzow, in the proof of Theorem 4).** Let $P$ be a polygon in the sense of [the art gallery problem](the-art-gallery-problem.md) that has $n$ corners whose coordinates are rational numbers, each written with at most $B$ bits, and let $k \ge 1$ be an integer. Then some existential [sentence over the reals](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/existential-theory-of-the-reals-and-the-class-er.md) $\Phi_k(P)$, of length $O(k^7 n^7 B^2)$, is true exactly when some set of exactly $k$ points is a guard set of $P$; such a sentence can be computed from $P$ and $k$ in time polynomial in $k$, $n$ and $B$.

## Depends on

- [The art gallery problem](the-art-gallery-problem.md)
- [The problem ETR and the class $\exists\mathbb{R}$](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/existential-theory-of-the-reals-and-the-class-er.md)

## Proof depends on

- [Membership in a polygon by signs of determinants](membership-in-a-polygon-by-signs-of-determinants.md)
- [Centroids of arrangement vertices witness guarding](centroids-of-arrangement-vertices-witness-guarding.md)
- [A polygon has guard sets of every size from ⌊n/3⌋ on](guard-sets-of-every-size-from-n-over-three-on.md)

## Expansion

A good expansion adds a page for a quantifier-free formula over the reals in four free variables $x, y, x', y'$, of length $O(nB)$ and computable from $P$ in polynomial time, that holds exactly when the closed segment from $(x, y)$ to $(x', y')$ is contained in $P$.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: §2, pp. 8–11, the formula $\Phi$ built from the predicates INTERSECT, CENTROID-DEFINED and CENTROID with variables for the guards, the intersection points and the centroids, and its length, p. 8 and p. 10. <https://arxiv.org/abs/1704.06969v4>
