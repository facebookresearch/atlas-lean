# Finite controllability of conjunctive-query containment under inclusion dependencies

For a set $\Sigma$ of integrity constraints and conjunctive queries $q, q'$, write $q \subseteq_\Sigma q'$ when $q(D) \subseteq q'(D)$ for every (finite) database $D$ that satisfies $\Sigma$. Write $q \subseteq^\infty_\Sigma q'$ when $q(D) \subseteq q'(D)$ for every possibly infinite database $D$ that satisfies $\Sigma$, with answers on infinite databases defined by assignments as for finite ones. For conjunctive queries $q, q'$ over a finite relational schema and a set $\Sigma$ of inclusion dependencies over it with nonempty attribute sequences,

$$
q \subseteq_\Sigma q' \iff q \subseteq^\infty_\Sigma q'.
$$

Every inclusion dependency here has nonempty attribute sequences ($k \ge 1$), as in the cited definition. The [linked syntax](../../dependencies-and-the-chase/ind.md) also allows arity zero, where $R[\,] \subseteq S[\,]$ says that $S$ is nonempty whenever $R$ is; such dependencies are excluded.

## Depends on

- [Answers of a conjunctive query](answers-of-a-conjunctive-query.md)
- [Satisfaction of an inclusion dependency](../../dependencies-and-the-chase/inclusion-dependencies-and-finite-implication.md)
- [Syntax of an inclusion dependency](../../dependencies-and-the-chase/ind.md)

## Proof depends on

- [Unrestricted conjunctive-query containment under inclusion dependencies via the chase](unrestricted-cq-containment-under-inds-via-the-chase.md)
- [Finite controllability of open-world conjunctive-query answering under inclusion dependencies](finite-controllability-of-owa-cq-answering-under-inds.md)
- [The result of the chase for inclusion dependencies satisfies them](../../dependency-reasoning/chase-for-functional-and-inclusion-dependencies/the-result-of-the-ind-chase-satisfies-the-dependencies.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 11.2 with $k \ge 1$ (pp. 77–78), Definition 17.7, Theorem 17.9 and Theorem 17.10 (p. 136; the textbook states Theorem 17.10 without proof).
- R. Rosati, "On the decidability and finite controllability of query processing in databases with incomplete information", in *Proceedings of the 25th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2006)*, ACM, 2006, pp. 356–365, doi:10.1145/1142351.1142404 (author's open copy at <https://www.diag.uniroma1.it/rosati/publications/Rosati-PODS-06.pdf>, pp. 5–6, 8), Section 4 (Theorem 3) and Section 7 (Corollary 1, freezing reduction from query containment to open-world query answering; full journal proofs in R. Rosati, *Journal of Computer and System Sciences* 77(3), 2011, pp. 572–594, doi:10.1016/j.jcss.2010.04.011 (not read; unverified)).
- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 1.2 (pp. 3–5), Corollary 1.3 (p. 5) and Theorem 1.2 (pp. 5, 21).
