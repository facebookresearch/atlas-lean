# Duschka-Genesereth-Levy: inverse rules yield maximally contained rewritings

For conjunctive view definitions and Datalog queries, the inverse-rules program computes exactly the certain answers from a view instance, and it can be turned into a function-free Datalog program over the views that is a maximally contained rewriting of the query.

**Theorem (Duschka, Genesereth and Levy, 2000).** Let $\mathcal{V}$ be a finite set of views, each defined by a conjunctive query $V(\bar x) \leftarrow B(\bar x, \bar y)$ over a global schema without comparisons or negation, where $\bar x$ are the head variables and $\bar y$ the remaining body variables, and let $Q$ be a Datalog query (without built-in predicates or negation) over the global schema with a distinguished goal predicate. A *view instance* $\mathcal{I}$ assigns to each view a finite relation over a set of constants. The *inverse rules* of a view $V$ are the rules $p(\bar t) \leftarrow V(\bar x)$, one for each atom $p(\bar u)$ of $B$, where $\bar t$ is obtained from $\bar u$ by replacing each variable $y \in \bar y$ by the Skolem term $f_{V,y}(\bar x)$, with a fresh function symbol $f_{V,y}$ per view and variable. Let $P$ be $Q$ together with all inverse rules, a logic program with function symbols. A tuple of constants $\bar c$ is a *certain answer* of $Q$ on $\mathcal{I}$ (open-world assumption) if $\bar c \in Q(D)$ for every finite global database $D$ with $\mathcal{I}(V) \subseteq V(D)$ for all $V \in \mathcal{V}$. Then:

1. for every view instance $\mathcal{I}$, the tuples consisting only of constants in the goal relation of the least model of $P$ over $\mathcal{I}$ are exactly the certain answers of $Q$ on $\mathcal{I}$ (tuples containing Skolem terms are discarded);
2. there is a function-free Datalog program $P^{\mathrm{ff}}$ over the view predicates that computes, on every view instance, exactly those constant tuples; and $P^{\mathrm{ff}}$ is a maximally contained rewriting of $Q$: for every Datalog program $P'$ over the view predicates such that $P'(\mathcal{I})$ consists of certain answers of $Q$ on $\mathcal{I}$ for every $\mathcal{I}$, we have $P'(\mathcal{I}) \subseteq P^{\mathrm{ff}}(\mathcal{I})$ for every $\mathcal{I}$.

## Expansion

The inverse rules build from $\mathcal{I}$ the canonical global database in which every existential body variable of a view tuple is witnessed by a Skolem term; it is a possible database (each view tuple is reproduced by its own Skolem witnesses), and it maps into every possible database by a homomorphism fixing the constants (send the Skolem witnesses of a view tuple to the values witnessing that tuple). Since Datalog queries are preserved under homomorphisms and are monotone, a constant tuple is derived on the canonical database iff it is derived on every possible database, which is item 1. For item 2, Skolem terms in $P$ only arise from inverse rules and are never nested, because $Q$ has no function symbols; one introduces, for each intensional predicate of $Q$ and each pattern recording which argument positions carry which Skolem functions of which view arguments, a specialized function-free predicate, and keeps only patterns with constant goal tuples. Maximal containment follows from item 1, since $P^{\mathrm{ff}}$ returns all certain answers.

Key unstated prerequisites needed before this node is ready for formalization:

- Inverse rules and the canonical database with depth-one Skolem terms built from a view instance.
- Preservation of Datalog queries under homomorphisms fixing constants.
- Elimination of non-nested Skolem terms by specializing intensional predicates to argument patterns.

## Depends on

- [Rewritings of conjunctive queries using views](../../views-and-query-rewriting/rewritings-of-conjunctive-queries-using-views.md)
- [Datalog programs and the immediate consequence operator](../../datalog/datalog-programs-and-the-immediate-consequence-operator.md)
- [Open-world semantics and certain answers with nulls](../../bags-and-nulls/open-world-semantics-and-certain-answers-with-nulls.md)

## Proof depends on

- [Rewritings of conjunctive queries using views](../../views-and-query-rewriting/rewritings-of-conjunctive-queries-using-views.md)
- [Datalog programs and the immediate consequence operator](../../datalog/datalog-programs-and-the-immediate-consequence-operator.md)
- [Open-world semantics and certain answers with nulls](../../bags-and-nulls/open-world-semantics-and-certain-answers-with-nulls.md)
- [Datalog queries are preserved under homomorphisms](../../datalog/homomorphism-preservation-and-containment/datalog-queries-are-preserved-under-homomorphisms.md)

## Sources

- O. M. Duschka, M. R. Genesereth and A. Y. Levy, "Recursive query plans for data integration", Journal of Logic Programming 43(1) (2000), pp. 49–73, [doi:10.1016/S0743-1066(99)00025-4](https://doi.org/10.1016/S0743-1066%2899%2900025-4) (the inverse-rules algorithm, its correctness for certain answers and maximal containment).
