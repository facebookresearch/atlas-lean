# Attack graph of a self-join-free Boolean conjunctive query

Fix a finite relational schema in which each relation symbol $R$ has arity $n_R\ge 1$ and primary-key positions $1,\ldots,k_R$, with $1\le k_R\le n_R$. Let $q$ be a finite set of atoms $R(t_1,\ldots,t_{n_R})$, where each term is a variable or a constant and the two sets of symbols are disjoint. The query is the conjunction of these atoms with all its variables existentially quantified. Assume that no two atoms in $q$ use the same relation symbol. For each $H\in q$, let $V_H$ be its set of variables and $K_H$ the subset occurring in its key positions. Put $V=\bigcup_{H\in q}V_H$. For $S\subseteq q$ and $X\subseteq V$, let $C_S(X)$ be the least subset $C$ of $V$ containing $X$ such that $K_H\subseteq C$ implies $V_H\subseteq C$ for every $H\in S$.

The attack graph has vertex set $q$. For distinct atoms $F,G\in q$, there is an edge $F\to G$ if and only if there is a sequence $F_0,\ldots,F_m$ of atoms of $q$, with $m\ge 1$, $F_0=F$, and $F_m=G$, such that each consecutive pair $F_i,F_{i+1}$, for $0\le i<m$, shares a variable outside $C_{q\setminus\{F\}}(K_F)$. This sequence is a witness and may repeat atoms. An edge $F\to G$ is weak if $K_G\subseteq C_q(K_F)$ and strong otherwise. A directed cycle consists of at least two distinct vertices with an edge from each to the next and from the last to the first. The cycle is weak if every edge on it is weak and strong otherwise.

## Depends on

- [Schema](../../conjunctive-queries-and-join-processing/conjunctive-queries/schema.md)

## Proof depends on

None.

## Sources

- P. Koutris and J. Wijsen, *Consistent query answering for primary keys in logspace*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs 127, Article 23, Section 3, the paragraphs on atoms and Boolean conjunctive queries (p. 23:4), on functional dependencies and on the attack graph (p. 23:5), and the definitions of weak and strong attacks and strong cycles (p. 23:6); the source states these definitions with functional dependencies over the variables, and this page takes the case where no relation name is declared consistent. <https://doi.org/10.4230/LIPIcs.ICDT.2019.23>
- Paraschos Koutris and Jef Wijsen, "A Trichotomy in the Data Complexity of Certain Query Answering for Conjunctive Queries", PODS (2015), full version arXiv:1501.07864v1, Section 3, pp. 3–4; Section 4, p. 5; and Appendix A.1, pp. 24–25 (closure construction in the proof of Lemma 18).
