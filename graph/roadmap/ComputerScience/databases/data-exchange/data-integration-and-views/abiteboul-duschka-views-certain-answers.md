# Abiteboul-Duschka: complexity of answering queries using materialized views

Computing certain answers from materialized views is polynomial in data complexity for conjunctive views and Datalog queries under the open-world assumption, but becomes coNP-complete with inequalities in the query or under the closed-world assumption.

**Theorem (Abiteboul and Duschka, 1998).** Fix a global schema, a finite set of view definitions $V_i(\bar x_i) \leftarrow q_i$, and a query $Q$; complexity is data complexity, measured in the size of a *view instance* $\mathcal{I}$, which assigns a finite relation over constants to each view. Under the *open-world assumption* (sound views) a finite global database $D$ is *possible* if $\mathcal{I}(V_i) \subseteq q_i(D)$ for all $i$; under the *closed-world assumption* (exact views) if $\mathcal{I}(V_i) = q_i(D)$ for all $i$. A tuple of constants $\bar c$ is a *certain answer* to $Q$ if $\bar c \in Q(D)$ for every possible $D$ (vacuously, every tuple is certain when no possible database exists). Then:

1. for every choice of conjunctive views and every Datalog query $Q$, under the open-world assumption, the set of certain answers is computable in time polynomial in $\lvert \mathcal{I} \rvert$;
2. for every choice of conjunctive views and every conjunctive query with inequalities $Q$, under the open-world assumption, deciding whether a tuple is a certain answer is in $\mathsf{coNP}$; and there are fixed conjunctive views and a fixed conjunctive query with inequalities for which this problem is $\mathsf{coNP}$-hard;
3. for every choice of conjunctive views and conjunctive query $Q$, under the closed-world assumption, deciding whether a tuple is a certain answer is in $\mathsf{coNP}$; and there are fixed conjunctive views and a fixed conjunctive query for which it is $\mathsf{coNP}$-hard.

## Expansion

For item 1, the canonical possible database obtained by witnessing each existential variable of each view tuple with a fresh null maps homomorphically, fixing constants, into every possible database, and Datalog queries are preserved under such homomorphisms, so the certain answers are the null-free answers of $Q$ on it. For the $\mathsf{coNP}$ upper bounds, a counterexample is a possible database falsifying $\bar c$; one shows that, if a counterexample exists, one exists whose domain consists of the constants of $\mathcal{I}$, the constants of the query, and polynomially many further elements (the witnesses of the view tuples, possibly identified), so it can be guessed and checked in polynomial time, including the exactness test under the closed-world assumption. For the lower bounds, a fixed view exposes the edges of an input graph and colour choices, and non-3-colourability becomes certainty: in item 2 the query uses inequalities to detect a monochromatic edge among nulls standing for guessed colours, and in item 3 exactness of a view over a three-element colour relation restricts the nulls to the colours, so that a conjunctive query detecting a monochromatic edge suffices.

Key unstated prerequisites needed before this node is ready for formalization:

- Open- and closed-world semantics of materialized views and certain answers.
- Canonical databases with fresh nulls for conjunctive views and their homomorphisms into possible databases.
- The 3-colourability encodings for the $\mathsf{coNP}$ lower bounds.

## Depends on

- [Rewritings of conjunctive queries using views](../../views-and-query-rewriting/rewritings-of-conjunctive-queries-using-views.md)
- [Open-world semantics and certain answers with nulls](../../bags-and-nulls/open-world-semantics-and-certain-answers-with-nulls.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [Rewritings of conjunctive queries using views](../../views-and-query-rewriting/rewritings-of-conjunctive-queries-using-views.md)
- [Open-world semantics and certain answers with nulls](../../bags-and-nulls/open-world-semantics-and-certain-answers-with-nulls.md)
- [Datalog queries are preserved under homomorphisms](../../datalog/homomorphism-preservation-and-containment/datalog-queries-are-preserved-under-homomorphisms.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Sources

- S. Abiteboul and O. M. Duschka, "Complexity of answering queries using materialized views", Proceedings of the 17th ACM SIGACT-SIGMOD-SIGART Symposium on Principles of Database Systems (PODS 1998), pp. 254–263, [doi:10.1145/275487.275516](https://doi.org/10.1145/275487.275516) (the data complexity results for certain answers under the open- and closed-world assumptions).
