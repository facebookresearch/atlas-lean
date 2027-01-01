# Mnëv's universality theorem for planar point configurations

Every primary basic semialgebraic set defined over $\mathbb{Z}$ is stably equivalent to the realization space of a sign map on the triples of a finite set, that is, to a space of planar point configurations with prescribed orientations of all triples.

Let $n \ge 1$ and let $V \subseteq \mathbb{R}^n$ be a [primary basic semialgebraic set](primary-basic-semialgebraic-sets.md), defined by polynomial equations and strict polynomial inequalities with integer coefficients. Then there exist a finite set $X = \{1, \dots, N\}$, an alternating map $\chi \colon X^3 \to \{-1, 0, +1\}$ and a triple $B = (i, j, k) \in X^3$ with $\chi(i, j, k) = +1$ such that the [realization space](realization-space-of-a-planar-sign-map.md) $\mathcal{R}(\chi, B) \subseteq \mathbb{R}^{2N}$ is [stably equivalent](stable-equivalence-of-semialgebraic-families.md) to $V$.

If $V$ is empty, then $\mathcal{R}(\chi, B)$ is empty.

## Remarks

The source's claims beyond the statement above. The source derives the theorem from the universal partition theorem by writing $V$ as one member of the partition of $\mathbb{R}^n$ induced by its defining polynomials (Richter-Gebert 1995, §2.2, p. 5). It states that all sign maps arising in its arguments are chirotopes (Richter-Gebert 1995, §2.1, p. 3), and that when the set to be encoded is empty its construction yields a non-realizable $\chi$ (Richter-Gebert 1995, §4, p. 14). The theorem is Mnëv's; the source proves it with an algebraic part built from quadrilateral set relations in place of Shor's normal form (Richter-Gebert 1995, §1, p. 2, and §2.2, p. 5). Richter-Gebert and Ziegler state the version for polytopes: for every primary semialgebraic set $V$ defined over $\mathbb{Z}$ there are $d$ and a $d$-polytope with $d + 4$ vertices whose realization space is stably equivalent to $V$ (Richter-Gebert and Ziegler 1995, §2, pp. 3–4 of the arXiv version).

Other pages state related results. [Mnëv's universality theorem for oriented matroid realization spaces](mnev-universality-theorem.md) states the theorem with a finite simple rank-3 oriented matroid and the realization space of its vector configurations in place of the sign map $\chi$ and $\mathcal{R}(\chi, B)$.

## Depends on

- [Primary basic semialgebraic sets](primary-basic-semialgebraic-sets.md)
- [Realization space of a planar sign map](realization-space-of-a-planar-sign-map.md)
- [Stable equivalence of semialgebraic families](stable-equivalence-of-semialgebraic-families.md)

## Proof depends on

- [Mnëv's universal partition theorem for planar point configurations](mnev-universal-partition-theorem.md)

## Sources

- Jürgen Richter-Gebert, "Mnëv's universality theorem revisited", *Séminaire Lotharingien de Combinatoire* 34 (1995), Article B34h, §1, pp. 1–2, and §2.2, p. 5, <https://www.mat.univie.ac.at/~slc/s/s34berlin.html>.
- N. E. Mnëv, "The universality theorems on the classification problem of configuration varieties and convex polytopes varieties", in *Topology and Geometry: Rohlin Seminar*, Lecture Notes in Mathematics 1346, Springer, 1988, 527–543, <https://doi.org/10.1007/BFb0082792> (not read; unverified).
- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §8.6, Theorem 8.6.1, <https://doi.org/10.1017/CBO9780511586507> (not read; unverified).
- Jürgen Richter-Gebert and Günter M. Ziegler, "Realization spaces of 4-polytopes are universal", *Bulletin of the American Mathematical Society (N.S.)* 32(4) (1995), 403–412, <https://doi.org/10.1090/S0273-0979-1995-00604-X> (not read; unverified); arXiv version arXiv:math/9510217v1, §2, pp. 3–4, <https://arxiv.org/abs/math/9510217v1>.
