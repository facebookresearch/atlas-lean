# Finite determinacy of conjunctive queries is undecidable

No algorithm decides, given a finite set of conjunctive queries (the views) and a further conjunctive query, whether the views finitely determine the query, that is, whether any two finite databases with the same view answers give the same answer to the query.

**Theorem (Gogacz and Marcinkowski).** The conjunctive query finite determinacy problem is undecidable: there is no algorithm that, given a finite set $\mathcal{Q} = \{Q_1, \dots, Q_k\}$ of conjunctive queries and a conjunctive query $Q_0$ over a common relational schema (all part of the input), decides whether for all finite structures $\mathbb{D}_1, \mathbb{D}_2$ with $Q(\mathbb{D}_1) = Q(\mathbb{D}_2)$ for every $Q \in \mathcal{Q}$ one also has $Q_0(\mathbb{D}_1) = Q_0(\mathbb{D}_2)$.

The same authors proved earlier (LICS 2015) that the unrestricted version, with $\mathbb{D}_1, \mathbb{D}_2$ ranging over all structures, is undecidable; the two problems differ, since some $\mathcal{Q}$ finitely determines some $Q_0$ without determining it.

## Depends on

- [Finite determinacy of a query by views](../finite-determinacy-of-queries-by-views/finitely-determines.md)
- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Symmetric reachability for a halting rainworm](rainworm-halting-symmetric-reachability.md)

## Expansion

Section IV-B of arXiv:1512.01681v1 converts finite determinacy into a finite entailment problem. Replace each relation symbol by disjoint green and red copies of the same arity, leaving any fixed constant names shared. Two finite databases can be represented by one structure on the union of their domains, with the first database’s facts colored green and the second’s red. Adding isolated elements does not change either database’s query answers: every query variable occurs in a relational body atom, and no relational facts are added to either color. Conversely, keeping one color at a time and erasing its color gives two finite databases.

For each view $Q(\bar y)=\exists\bar x\,\Phi(\bar x,\bar y)$, let $\Phi^G$ and $\Phi^R$ be the two colored bodies. Put the following tuple-generating dependency and its color reverse into $T_{\mathcal Q}$, with $\bar z$ a fresh list replacing $\bar x$:

$$
\forall\bar x\,\forall\bar y\,\bigl(\Phi^G(\bar x,\bar y)\Longrightarrow\exists\bar z\,\Phi^R(\bar z,\bar y)\bigr).
$$

The displayed dependency says that a witness for a green view answer guarantees a red witness at the same answer tuple. Its reverse gives the opposite inclusion. Thus satisfaction of $T_{\mathcal Q}$ is exactly agreement on all views (Definition 3 and Lemma 4). The same two inclusions express agreement on the target query. Since exchanging the colors preserves $T_{\mathcal Q}$ and the class of its finite models, the green-to-red target inclusion holds in every finite model if and only if both inclusions do. This gives CQfDP.3: in every finite model of $T_{\mathcal Q}$, at each tuple, the green target query implies the red target query.

For the Boolean spider query, the connection from this entailment problem to green graph rewriting uses compilation and precompilation (Lemma 12 and Observation 13). In the resulting graph problem, finite forcing of the red spider is expressed by the presence of a 1–2 pattern in every finite model of the rules containing the designated starting edge.

The rainworm instruction model and the equality of symmetric reachability with forward reachability to the terminal word are given in the linked Lemma 23(1) page. The remaining rainworm arguments are the simulation establishing undecidability of nontermination (Lemma 21); the backward configuration invariants, forward uniqueness, and uniform one-step predecessor bound (Lemma 22); and preservation of the trail condition, the bound on backward depth by the length of the halting run, and finiteness of the predecessor set (Lemma 23(2–4)). Lemma 24 then connects the machine to the graph rules: nontermination forces the 1–2 pattern in every finite model containing the starting edge, while termination yields a finite model containing that edge and omitting the pattern.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "Red Spider Meets a Rainworm: Conjunctive Query Finite Determinacy Is Undecidable", Proceedings of the 35th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2016), pp. 121–134, 2016, <https://doi.org/10.1145/2902251.2902288>; Theorem 1 (main result) and Theorem 5 (equivalent form CQfDP.3) in the numbering of arXiv:1512.01681v1, <https://arxiv.org/abs/1512.01681v1>.
- Tomasz Gogacz and Jerzy Marcinkowski, "The Hunt for a Red Spider: Conjunctive Query Determinacy Is Undecidable", 30th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2015), pp. 281–292, 2015, <https://doi.org/10.1109/LICS.2015.35>; undecidability of unrestricted determinacy (prose), Theorem 1 of arXiv:1501.01817v2 (the copy read), <https://arxiv.org/abs/1501.01817v2>.
