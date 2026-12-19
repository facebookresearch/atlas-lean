# Homomorphism theorem for conjunctive queries with constants

Let $q(\bar x)$ and $q'(\bar x')$ be [conjunctive queries](../query.md), possibly with constants. Then $q$ is [contained](containment-equivalence-and-homomorphisms-of-conjunctive-queries.md) in $q'$ if and only if some [homomorphism](../hom-2.md) fixing every constant maps $q'$ to $q$, head onto head:

$$q \subseteq q' \iff (q', \bar x') \to (q, \bar x).$$

No hypothesis on the queries is needed; assignments range over all of $\mathbb N$, not over the active domain, and no safety condition is assumed. For queries without constants this is the [Chandra–Merlin containment criterion](../conjunctive-queries-and-the-chandra-merlin-theor/contained-iff-hom.md).

## Related topics

- [Frozen-body criterion](../contained-iff-mem-answers-canon-db.md): freezing the variables of $q$ above every constant, $q \subseteq q'$ exactly when the frozen head of $q$ is an [answer](../answers-of-a-conjunctive-query.md) of $q'$ on the frozen body of $q$.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Theorem 15.4 (Homomorphism Theorem, p. 119) and Corollary 15.6 (p. 120). The source states the theorem for queries of the same arity; the statement above, with no hypothesis on the queries and assignments ranging over all of $\mathbb N$, is derived here.
- A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational data bases", *Proceedings of the 9th ACM STOC*, 1977, pp. 77–90, as credited by the first source.
