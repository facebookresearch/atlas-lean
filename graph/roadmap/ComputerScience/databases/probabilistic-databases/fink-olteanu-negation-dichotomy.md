# Fink-Olteanu: dichotomy for queries with negation on probabilistic databases

For non-repeating relational algebra queries with equi-join, projection, selection and difference, probability computation on tuple-independent databases is polynomial time when the query is hierarchical in Fink and Olteanu's attribute-class sense, and #P-hard otherwise.

**Theorem (Fink and Olteanu, 2016).** Assume database schemas with unique attribute names. The class $1\mathrm{RA}^{-}$ consists of the queries built from relation symbols, each occurring at most once (non-repeating), by equi-join $Q_1 \bowtie_\rho Q_2$ with $\rho$ a conjunction of equalities $A_i = B_i$ between attributes $A_i$ of $Q_1$ and $B_i$ of $Q_2$; projection $\pi_{A_1, \dots, A_n}$; difference $Q_1 -_\rho Q_2$, where the results of $Q_1$ and $Q_2$ are over schemas $\{A_1, \dots, A_n\}$ and $\{B_1, \dots, B_n\}$ and $\rho$ is the attribute mapping $(A_1 \leftrightarrow B_1) \wedge \dots \wedge (A_n \leftrightarrow B_n)$; and selection $\sigma_{A \theta c}$ comparing an attribute with a constant by an arithmetic comparison $\theta$. Union is not used. The *attribute class* $[A]$ of an attribute $A$ in $Q$ consists of $A$ and all attributes made equal to $A$ by an equi-join or mapped to $A$ by a difference, closed transitively. A query $Q \in 1\mathrm{RA}^{-}$ is *hierarchical* if for every pair of attribute classes $[A]$ and $[B]$ containing no attribute of $Q$'s result and no attribute in a selection with an equality condition $A = c$, there is no triple of relation symbols $R, S, T$ of $Q$ such that $R$ has attributes in $[A]$ and none in $[B]$, $S$ has attributes in both $[A]$ and $[B]$, and $T$ has attributes in $[B]$ and none in $[A]$. In a tuple-independent probabilistic database each tuple is present independently with a given rational probability; the evaluation problem for a fixed $Q$ asks, given such a database $D$, for the probability of each tuple of $Q$'s result (for a Boolean $Q$, the probability that $Q$ holds). Then:

1. if $Q$ is hierarchical, the evaluation problem for $Q$ is solvable in time polynomial in the size of $D$, with exact rational arithmetic;
2. if $Q$ is not hierarchical, the evaluation problem for $Q$ is $\#\mathsf{P}$-hard;
3. whether a given $1\mathrm{RA}^{-}$ query is hierarchical can be decided in logarithmic space;
4. on self-join-free conjunctive queries, which use only equi-join, projection and selection, being hierarchical in this sense is the usual hierarchical property, so the theorem contains the Dalvi–Suciu dichotomy for that class.

## Expansion

Selections are resolved first, since a selection on a tuple-independent relation is again tuple-independent; an equality selection $A = c$ fixes the value of the class $[A]$, which is why such classes are ignored in the test. A non-Boolean query reduces to one Boolean query per result tuple, obtained by setting its exported attributes to that tuple; such a query is again hierarchical, which explains why the result's classes are ignored.

Tractability (Lemma 3.1) follows the source's chain for a Boolean hierarchical $Q$. By Lemma 3.5, $Q$ is equivalent to a relational calculus query $Q_{\mathrm{RC}}$ in the existential calculus $\mathrm{RC}^{\exists}$ that is RC-hierarchical (Definition 3.2: in every subquery $\exists X\, F$ the variable $X$ occurs in every relation atom of $F$) and $\exists$-consistent (Definition 3.3: a single total order of the variables is compatible with the nesting of quantifiers in every disjunct), obtained by translating difference to conjunction with negation and pushing negation and quantifiers down. By Lemma 3.8, for a tuple-independent database $D$ one builds an ordered binary decision diagram for the formula annotating the result of $Q_{\mathrm{RC}}$, under the variable order induced by the quantifier order, of size and in time $O(\lvert D \rvert \cdot 2^{\lvert Q_{\mathrm{RC}} \rvert})$, and the probability is read off this diagram in one bottom-up pass (Corollary 3.9).

Hardness is by reduction from counting the models of positive bipartite DNF formulas, equivalently positive partitioned 2-CNF formulas. A query is not hierarchical exactly when it matches one of $48$ minimal hard patterns, binary trees with leaves $A$, $AB$, $B$ and inner nodes join or difference, mapped to the parse tree of the query with the leaves going to the relations $R$, $S$, $T$ of the forbidden triple. For each pattern the source gives a specific reduction populating $R$, $S$, $T$ so that the annotation of the result is the input formula or its negation, the other relations being chosen not to interfere; some reductions use one probabilistic relation and some use two.

Key unstated prerequisites needed before this node is ready for formalization:

- The syntax of $1\mathrm{RA}^{-}$, attribute classes, exported attributes, polarity of operators and the hierarchical property.
- Tuple-independent probabilistic databases, lineage annotations of query results, and the reduction to Boolean queries.
- The translation to $\mathrm{RC}^{\exists}$ with RC-hierarchical and $\exists$-consistent rewritings (Lemma 3.5), the OBDD construction with its size bound (Lemma 3.8), and linear-pass probability computation on the diagram (Corollary 3.9).
- The characterization of non-hierarchical queries by the minimal hard patterns and the per-pattern reductions from positive bipartite DNF model counting.

## Depends on

- [Tuple-independent probabilistic databases and query probability](tuple-independent-probabilistic-databases.md)
- [Self-join-free conjunctive queries: polynomial time when hierarchical, #P-hard otherwise](self-join-free-cqs-are-tractable-iff-hierarchical.md)
- [The counting class $\#P$](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Tuple-independent probabilistic databases and query probability](tuple-independent-probabilistic-databases.md)
- [Self-join-free conjunctive queries: polynomial time when hierarchical, #P-hard otherwise](self-join-free-cqs-are-tractable-iff-hierarchical.md)
- [Counting satisfying assignments of positive partitioned 2-CNF formulas is #P-complete](counting-assignments-of-positive-partitioned-2-cnf-is-sharp-p-complete.md)
- [Binary decision diagram](../../../Logic/propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/bdd.md)
- [Evaluation of a binary decision diagram](../../../Logic/propositional-logic/binary-decision-diagrams/reduced-ordered-binary-decision-diagrams-canonic/eval.md)
- [The counting class $\#P$](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Sources

- R. Fink and D. Olteanu, "Dichotomies for queries with negation in probabilistic databases", *ACM Transactions on Database Systems* 41(1) (2016), Article 4, [doi:10.1145/2877203](https://doi.org/10.1145/2877203); numbering as in the authors' copy, [https://www.cs.ox.ac.uk/dan.olteanu/papers/fo-tods16.pdf](https://www.cs.ox.ac.uk/dan.olteanu/papers/fo-tods16.pdf) (Theorem 1.1; Definition 1.2 and the following remark on LOGSPACE recognition; §2.1 for the syntax of $1\mathrm{RA}^{-}$, selections and attribute classes; Lemma 3.1 with Lemma 3.5, Lemma 3.8, Definitions 3.2 and 3.3 and Corollary 3.9 for tractability; §1 for the minimal hard patterns and the reductions from positive bipartite DNF counting).
