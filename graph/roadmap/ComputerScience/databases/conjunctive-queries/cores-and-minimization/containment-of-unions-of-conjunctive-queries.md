# Containment of unions of conjunctive queries

Consider finite lists $q = (q_1, \dots, q_n)$ and $q' = (q'_1, \dots, q'_m)$ of [conjunctive queries with constants](../query.md), read as unions, possibly empty and with no condition on heads or arities. On a database $D$, the [answers of the union](../uanswers.md) $q$ are the tuples that are [answers](../answers-2.md) of some $q_i$ on $D$, with assignments ranging over all values. The union $q$ is [contained](../ucontained.md) in $q'$, written $q \subseteq q'$, if on every database every answer of $q$ is an answer of $q'$.

**Theorem (Sagiv–Yannakakis).** $q \subseteq q'$ if and only if for every $i \in [n]$ there is $j \in [m]$ with $q_i$ [contained](../contained-2.md) in $q'_j$.

## Remarks

A union of conjunctive queries (UCQ) of arity $k$ over a schema, $q = q_1 \cup \dots \cup q_n$, is such a list with [at least one disjunct, every disjunct admissible over the schema and all disjuncts with the same head tuple](../ucqadmissible.md) $\bar x$ of length $k$, with $q(D) = q_1(D) \cup \dots \cup q_n(D)$; the theorem applies to UCQs as a special case.

## Related topics

- [Homomorphism theorem for conjunctive queries with constants](homomorphism-theorem-for-conjunctive-queries-with-constants.md): for conjunctive queries $q(\bar x)$ and $q'(\bar x')$, possibly with constants, $q \subseteq q'$ exactly when some homomorphism fixing every constant maps $(q', \bar x')$ to $(q, \bar x)$, head onto head.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Proposition 29.1 (p. 261).
- Y. Sagiv and M. Yannakakis, "Equivalences among relational expressions with the union and difference operators", *J. ACM* 27(4) (1980) 633–655, as credited by Abiteboul, Hull and Vianu, Exercise 6.14.
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Exercise 6.14.
