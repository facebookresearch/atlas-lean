# Attack-graph trichotomy for consistent query answering

Fix the infinite totally ordered set $\mathbf{dom}$ of constants of
[Blocks and repairs under primary keys](blocks-and-repairs-under-primary-keys.md). Let $q$ be a self-join-free Boolean
conjunctive query over a database schema with one primary key per relation name, where every relation may violate its
primary key, and consider the decision problem $\mathrm{CERTAINTY}(q)$: given a
database $db$, does every repair of $db$ satisfy $q$? Exactly one of the following three cases applies, according to
the [attack graph](conjunctive-query-attack-graph.md) of $q$.

1. If the attack graph of $q$ is acyclic, then $\mathrm{CERTAINTY}(q)$ is in $\mathsf{FO}$: there is a first-order
   sentence $\varphi$ over the schema, using equality and constant symbols (each interpreted as itself) but neither the
   order $\le$ nor any other built-in predicate or function symbol, such that for every database $db$, $\varphi$ is
   true in $db$ if and only if every repair of $db$ satisfies $q$.
2. If the attack graph of $q$ has a directed cycle but no strong cycle, then $\mathrm{CERTAINTY}(q)$ is
   $\mathsf{L}$-complete: it is in deterministic logarithmic space and is $\mathsf{L}$-hard.
3. If the attack graph of $q$ has a strong cycle, then $\mathrm{CERTAINTY}(q)$ is $\mathsf{coNP}$-complete.

## Remarks

The source's claims beyond the statement above.

- In case 2, $\mathrm{CERTAINTY}(q)$ is moreover expressible in symmetric stratified Datalog extended with a
  minimum operator (Koutris and Wijsen, ICDT 2019, Theorem 28, p. 23:17). For each $\ell$, that operator groups the
  tuples of a relation of arity $2\ell$ by their first $\ell$ positions and keeps, in each group, the least value of
  the last $\ell$ positions under a total order on $\mathbf{dom}^\ell$, for example the lexicographic order induced by
  $\le$; the source states that its results do not depend on the choice of that order and that the queries of its
  study are order-invariant (ICDT 2019, Section 3, paragraph on symmetric stratified Datalog, p. 23:7).
- Which of the three cases applies can be decided in time quadratic in the size of $q$ (Koutris and Wijsen, ICDT 2019,
  Theorem 4, p. 23:6, restating the earlier journal result that the paper cites as [20]).
- In an earlier preprint by the same authors, the $\mathsf{L}$-hardness for a cyclic attack graph is obtained
  by a first-order many-one reduction from $\mathrm{CERTAINTY}(q_0)$ for $q_0 = \{R_0(x, y), S_0(y, x)\}$, where both
  relation names have primary key $\{1\}$, to $\mathrm{CERTAINTY}(q)$ (arXiv:1501.07864v1, Lemmas 6 and 7, p. 7).
  The source is an unrefereed preprint.

## Depends on

- [Certainty of a Boolean query under primary keys](certainty-of-a-boolean-query-under-primary-keys.md)
- [Attack graph of a self-join-free Boolean conjunctive query](conjunctive-query-attack-graph.md)
- [Satisfies](../../conjunctive-queries-and-join-processing/conjunctive-queries/satisfies-2.md): a repair satisfies the Boolean query $q$ when some assignment
  satisfies the body of $q$ in it.
- [Relational calculus and domain independence](../../relational-calculus/relational-calculus-and-domain-independence.md), for first-order formulas over a database schema with constants and equality.
- [Deterministic logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [Grounding a variable preserves attack-graph acyclicity](acyclic-attacks-after-grounding.md)

## Sources

- P. Koutris and J. Wijsen, *Consistent query answering for primary keys in logspace*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs 127, Article 23, Theorem 28 (p. 23:17), with Definition 1 (consistent rewritings, p. 23:2), the infinite totally ordered set of constants (Section 3, p. 23:3) and the definition of $\mathsf{FO}$ in Section 3 (p. 23:4); the statement above is the case of Theorem 28 where no relation name is declared consistent. <https://doi.org/10.4230/LIPIcs.ICDT.2019.23>
- J. Wijsen, *Foundations of query answering on inconsistent databases*, SIGMOD Record 48(3), 2019, Section 5.2, Theorem 1 (for primary keys and a self-join-free Boolean conjunctive query, CERTAINTY is in FO, L-complete or coNP-complete, and it is decidable which case applies), p. 12. <https://sigmodrecord.org/publications/sigmodRecord/1909/pdfs/03_Principles_Wijsen.pdf>
- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Theorem 2 (p. 6), which states case 2 in an earlier, weaker form: in P and L-hard. Background reference; the source is an unrefereed preprint. <https://arxiv.org/pdf/1501.07864v1>
- P. Koutris and D. Suciu, *A dichotomy on the complexity of consistent query answering for atoms with simple keys*, arXiv:1212.6636 (ICDT 2014) (not read; unverified). Background reference. <https://arxiv.org/pdf/1212.6636>
