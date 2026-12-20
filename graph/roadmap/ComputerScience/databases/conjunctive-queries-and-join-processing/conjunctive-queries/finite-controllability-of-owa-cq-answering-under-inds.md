# Finite controllability of open-world conjunctive-query answering under inclusion dependencies

Fix a countably infinite value domain. Let $S$ be a finite relational schema, let $D$ be a finite database over $S$, let $\Sigma$ be a set of [inclusion dependencies](../../dependencies-and-the-chase/ind.md) over $S$ with nonempty attribute sequences ($k \ge 1$), and let $q(\bar x)$ be a conjunctive query over $S$ (possibly with constants, as in [answers of a conjunctive query](answers-of-a-conjunctive-query.md)). For every tuple $\bar a$ of domain values of the same length as $\bar x$, $\bar a \in q(B)$ for every finite database $B \supseteq D$ satisfying $\Sigma$ if and only if $\bar a \in q(B)$ for every possibly infinite database $B \supseteq D$ satisfying $\Sigma$ (with answers on infinite databases defined by assignments as for finite ones). In particular, for a Boolean conjunctive query $q$, $q$ holds in every finite database $B \supseteq D$ satisfying $\Sigma$ if and only if $q$ holds in every possibly infinite database $B \supseteq D$ satisfying $\Sigma$. Every inclusion dependency here has nonempty attribute sequences ($k \ge 1$); arity-zero inclusion dependencies ($R[\,] \subseteq S[\,]$) are excluded.

## Depends on

- [Answers of a conjunctive query](answers-of-a-conjunctive-query.md)
- [Satisfaction of an inclusion dependency](../../dependencies-and-the-chase/inclusion-dependencies-and-finite-implication.md)
- [Syntax of an inclusion dependency](../../dependencies-and-the-chase/ind.md)

## Proof depends on

- [Finite controllability of UCQ entailment for the guarded fragment](finite-controllability-of-ucq-entailment-for-gf.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 1.2 (inclusion dependencies as guarded tuple-generating dependencies, pp. 3–5), Corollary 1.3 (p. 5) and Theorem 1.2 (pp. 5, 21).
- R. Rosati, "On the decidability and finite controllability of query processing in databases with incomplete information", in *Proceedings of the 25th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2006)*, ACM, 2006, pp. 356–365, doi:10.1145/1142351.1142404 (author's open copy at <https://www.diag.uniroma1.it/rosati/publications/Rosati-PODS-06.pdf>, pp. 5–6), Section 4, Definitions 1–2, Lemmas 1–4 and Theorem 3 (proof sketch via the finite chase; full journal proof in R. Rosati, *Journal of Computer and System Sciences* 77(3), 2011, pp. 572–594, doi:10.1016/j.jcss.2010.04.011 (not read; unverified)).
- A. Calì, G. Gottlob and M. Kifer, "Taming the infinite chase: query answering under expressive relational constraints", *Journal of Artificial Intelligence Research* 48, 2013, pp. 115–174, doi:10.1613/jair.3873; read as arXiv:1212.3357v2 (<https://arxiv.org/abs/1212.3357v2>), Section 2.8, Lemma 2.18 (p. 11, reduction from non-Boolean to Boolean conjunctive query evaluation).
