# The quaternion algebra ramified at p and infinity and its maximal orders

For a prime $p$, there is, up to isomorphism, exactly one quaternion algebra $B_{p,\infty}$ over $\mathbb{Q}$ ramified exactly at $p$ and $\infty$. For $p \equiv 3 \pmod 4$ it is $\mathbb{Q}\langle i, j\rangle$ with $i^2 = -1$ and $j^2 = -p$, and in it the right order of a left ideal of a maximal order is again a maximal order.

For rational numbers $a, b$, let $(a, b)_{\mathbb{Q}}$ be the quaternion algebra $\mathbb{Q}\langle i, j\rangle$ with $i^2 = a$, $j^2 = b$ and $ij = -ji$, with conjugation $\overline{x_0 + x_1 i + x_2 j + x_3 ij} = x_0 - x_1 i - x_2 j - x_3 ij$ and reduced norm $\mathrm{nrd}(x) = x\bar{x}$. Say that $(a, b)_{\mathbb{Q}}$ is [ramified exactly at $p$ and $\infty$](../../../../../Algebra/associative-algebras/central-simple-and-quaternion-algebras/orders-in-quaternion-algebras-and-optimal-embedd/order/is-definite-ramified-exactly-at.md) when $a < 0$, $b < 0$, and for every prime $\ell$ the algebra $(a, b)_{\mathbb{Q}} \otimes_{\mathbb{Q}} \mathbb{Q}_\ell$ is a division algebra exactly when $\ell = p$. Let $p$ be a prime. Then:

1. there are $a, b \in \mathbb{Q}$ with $(a, b)_{\mathbb{Q}}$ ramified exactly at $p$ and $\infty$, and any two such algebras are isomorphic as $\mathbb{Q}$-algebras; this algebra is $B_{p,\infty}$;
2. if $p \equiv 3 \pmod 4$, then $(-1, -p)_{\mathbb{Q}}$ is ramified exactly at $p$ and $\infty$, and $\mathrm{nrd}(x_0 + x_1 i + x_2 j + x_3 ij) = x_0^2 + x_1^2 + p(x_2^2 + x_3^2)$ for all $x_0, x_1, x_2, x_3 \in \mathbb{Q}$;
3. if $(a, b)_{\mathbb{Q}}$ is ramified exactly at $p$ and $\infty$, then for every [maximal order](../../../../../Algebra/associative-algebras/central-simple-and-quaternion-algebras/orders-in-quaternion-algebras-and-optimal-embedd/order/is-maximal-order.md) $\mathcal{O}$ of it and every [left $\mathcal{O}$-ideal](is-left-ideal.md) $I$, a full $\mathbb{Z}$-lattice with $\mathcal{O} I \subseteq I$ that need not lie in $\mathcal{O}$, the [right order](right-order.md) $\mathcal{O}_R(I) = \{x : I x \subseteq I\}$ is a maximal order.

## Remarks

The [reduced norm and equivalence of left ideals](norm-and-equivalence-of-left-ideals.md) of a maximal order are defined on a page of their own.

## Sources

- David Kohel, Kristin Lauter, Christophe Petit and Jean-Pierre Tignol, "On the quaternion $\ell$-isogeny path problem", *LMS Journal of Computation and Mathematics* 17A (2014); read as arXiv:1406.0981v1, <https://arxiv.org/abs/1406.0981v1>, whose numbering is used: Section 2.2 (quaternion algebras, $B_{p,\infty}$, the presentation $\mathbb{Q}\langle i, j\rangle$ and the reduced norm) and Section 2.4 (left ideals of a maximal order).
- Max Deuring, "Die Typen der Multiplikatorenringe elliptischer Funktionenkörper", *Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg* 14 (1941).
