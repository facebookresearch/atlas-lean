# Unrestricted conjunctive-query containment under inclusion dependencies via the chase

Fix a countably infinite value domain. Let $S$ be a finite relational schema, let $q(\bar x)$ and $q'(\bar x')$ be conjunctive queries of the same arity over $S$ (possibly with constants, as in [answers of a conjunctive query](answers-of-a-conjunctive-query.md)), and let $\Sigma$ be a set of inclusion dependencies over $S$ with nonempty attribute sequences ($k \ge 1$). Write $q \subseteq^\infty_\Sigma q'$ when $q(D) \subseteq q'(D)$ for every possibly infinite database $D$ over $S$ that satisfies $\Sigma$, with answers on infinite databases defined by assignments as for finite ones. Writing $A_q$ and $A_{q'}$ for the sets of body atoms of $q$ and $q'$ and $\mathrm{Chase}(q, \Sigma) = \mathrm{Chase}(A_q, \Sigma)$ for the inclusion-dependency chase of $A_q$ under $\Sigma$,

$$
q \subseteq^\infty_\Sigma q' \iff (A_{q'}, \bar x') \to (\mathrm{Chase}(q, \Sigma), \bar x).
$$

Every inclusion dependency here has nonempty attribute sequences ($k \ge 1$), as in the cited definition. The [linked syntax](../../dependencies-and-the-chase/ind.md) also allows arity zero, where $R[\,] \subseteq S[\,]$ states that $S$ is nonempty whenever $R$ is; such dependencies are excluded.

## Depends on

- [Answers of a conjunctive query](answers-of-a-conjunctive-query.md)
- [Containment, equivalence and homomorphisms of conjunctive queries](cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md)
- [Satisfaction of an inclusion dependency](../../dependencies-and-the-chase/inclusion-dependencies-and-finite-implication.md)
- [Syntax of an inclusion dependency](../../dependencies-and-the-chase/ind.md)
- [The chase for inclusion dependencies](../../dependency-reasoning/chase-for-functional-and-inclusion-dependencies/the-chase-for-inclusion-dependencies.md)

## Proof depends on

- [The result of the chase for inclusion dependencies satisfies them](../../dependency-reasoning/chase-for-functional-and-inclusion-dependencies/the-result-of-the-ind-chase-satisfies-the-dependencies.md)
- [Universality of the chase for inclusion dependencies](../../dependency-reasoning/chase-for-functional-and-inclusion-dependencies/universality-of-the-ind-chase.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 11.2 with $k \ge 1$ (pp. 77–78), Theorem 17.3 (p. 133), and Definition 17.7, Theorem 17.8 and Theorem 17.9 (p. 136).
- A. Calì, G. Gottlob and M. Kifer, "Taming the infinite chase: query answering under expressive relational constraints", *Journal of Artificial Intelligence Research* 48, 2013, pp. 115–174, doi:10.1613/jair.3873; read as arXiv:1212.3357v2 (<https://arxiv.org/abs/1212.3357v2>), Section 2.6, Theorem 2.11 (p. 9, stated for general tuple-generating dependencies).
