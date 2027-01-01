# UCQ-rewritability of a conjunctive query with datalog rules is undecidable

It is undecidable whether a Boolean conjunctive query together with a finite set of conjunctive datalog rules has a UCQ-rewriting.

Use the terms of [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md): the rules are conjunctive existential rules without existential variables and with atomic heads, over predicates $\mathcal P$ and without constants, and $(Q, \mathcal R)$ is *UCQ-rewritable* when some finite union of conjunctive queries $\mathcal Q'$ satisfies $F \models \mathcal Q'$ if and only if $F, \mathcal R \models Q$ for every fact base $F$.

**Theorem.** There is no algorithm that decides, given a finite set $\mathcal R$ of such rules and a Boolean conjunctive query $Q$ over $\mathcal P$, whether $(Q, \mathcal R)$ is UCQ-rewritable.

## Expansion

A good expansion first checks the theorem against Section 5 of the source below, where this problem is the one that the proof of Theorem 6 starts from. It then adds pages for:

- uniform boundedness of a set of conjunctive datalog rules, with its definition, in which input databases may contain intensional facts, and its undecidability, both taken from the work that the source names for them;
- the equivalence between uniform boundedness of a set $\mathcal R$ of conjunctive datalog rules and UCQ-rewritability of $(Q, \mathcal R)$ for every atomic query $Q$ all of whose variables are answer variables, with the definition of UCQ-rewritability for queries with answer variables;
- the finiteness, up to renaming of variables, of the set of these atomic queries over $\mathcal P$, and why the constant-free ones suffice for a fixed signature;
- the passage from an atomic query with answer variables to a Boolean conjunctive query, by adding an atom of a fresh predicate over all its variables, and why this preserves rewritability;
- the restriction to constant-free rules with atomic heads, which also needs justification.

## Depends on

- [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The undecidability of uniform boundedness of datalog programs, which is reduced to this problem through the steps listed under Expansion.

## Sources

- Michel Leclère, Marie-Laure Mugnier and Guillaume Pérution-Kihli, "Query Rewriting with Disjunctive Existential Rules and Mappings", in *Proceedings of the 20th International Conference on Principles of Knowledge Representation and Reasoning (KR 2023)*, pp. 429–439, 2023, <https://doi.org/10.24963/kr.2023/42>; arXiv:2306.05973v1, <https://arxiv.org/abs/2306.05973v1>, Section 5, footnote 3, and the proof of Theorem 6 in Appendix C, where this problem is the one reduced from; both places credit the undecidability of uniform boundedness to H. Gaifman, H. Mairson, Y. Sagiv and M. Y. Vardi, *Undecidable optimization problems for database logic programs*, Journal of the ACM 40(3), 1993 (not read; unverified).
