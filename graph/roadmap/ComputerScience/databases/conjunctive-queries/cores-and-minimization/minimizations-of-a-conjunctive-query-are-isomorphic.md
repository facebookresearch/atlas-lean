# Minimizations of a conjunctive query are isomorphic

Let $S$ be a [schema](../schema.md) and $q$ a conjunctive [query](../query.md). Any two [minimizations](../is-minimization.md) $q_1$ and $q_2$ of $q$ over $S$ are [isomorphic](../iso.md). Minimizations are admissible over $S$ by definition.

## Related topics

- [Minimizations and cores of conjunctive queries](minimizations-and-cores-of-conjunctive-queries.md): a minimization of $q$ is an equivalent query over $\mathbf S$ with the fewest body atoms, and a core of $q$ is a sub-body that receives a head-fixing homomorphism from $q$ and admits none to a smaller sub-body.
- [Every conjunctive query has a core, and every core is a minimization](every-conjunctive-query-has-a-core-and-cores-are-minimizations.md): every conjunctive query has a core, and every core of $q$ is a minimization of $q$.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Proposition 16.7, Lemma 16.8 and Corollary 16.9 (pp. 128–129).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Proposition 6.2.9 (p. 120).
