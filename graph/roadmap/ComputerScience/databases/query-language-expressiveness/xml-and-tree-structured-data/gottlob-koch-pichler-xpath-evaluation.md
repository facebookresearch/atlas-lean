# Gottlob-Koch-Pichler: polynomial-time XPath 1.0 evaluation

XPath 1.0 can be evaluated in time polynomial in the query and the document, and Core XPath node-set queries in time linear in each; deciding whether a node is selected is P-complete for Core XPath and LOGCFL-complete for its positive fragment.

**Theorem (Gottlob, Koch and Pichler, 2003 and 2005).** Documents are finite ordered unranked labelled trees $D$. *Core XPath* consists of location paths built from the XPath axes (self, child, parent, descendant, descendant-or-self, ancestor, ancestor-or-self, following-sibling, preceding-sibling, following, preceding), node tests by label or wildcard, and predicates (filters) that are Boolean combinations ($\mathrm{and}$, $\mathrm{or}$, $\mathrm{not}$) of location paths; *positive Core XPath* is Core XPath without $\mathrm{not}$. A query $Q$ applied to a set $C$ of context nodes of $D$ returns a set $Q(C)$ of nodes. Then:

1. the value of every XPath 1.0 expression at a given context (node, position, size) can be computed in time polynomial in $\lvert Q \rvert + \lvert D \rvert$, under the paper's assumption that the XPath 1.0 functions and operators run in polynomial time on values of polynomial size;
2. for Core XPath, given $Q$, $D$ and $C$, the node set $Q(C)$ can be computed in time $O(\lvert D \rvert \cdot \lvert Q \rvert)$;
3. the decision problem, given $Q$, $D$, a context node $c$ and a node $v$, whether $v \in Q(\{c\})$, is $\mathsf{P}$-complete for Core XPath (and hence for XPath 1.0) and $\mathsf{LOGCFL}$-complete for positive Core XPath, in combined complexity, under logspace reductions.

Item 2 concerns node-set outputs; the binary relation of all pairs (context node, selected node) of a descendant query on a path document already has quadratically many pairs, so it is not computed in linear time.

## Expansion

Item 1 replaces the naive recursive evaluation, which recomputes subexpressions for every context and is exponential in the worst case, by dynamic programming over context-value tables that store, for each subexpression and each context triple, its value; the number of contexts is polynomial in $\lvert D \rvert$. Item 2 evaluates each axis as a function from node sets to node sets computable in time $O(\lvert D \rvert)$ by a traversal of the tree, and predicates as node sets computed bottom-up over the query, Boolean connectives being set operations. For item 3, $\mathsf{P}$-hardness reduces the monotone circuit value problem, the negation in predicates being used to simulate the alternation between gate levels, and positive Core XPath is placed in $\mathsf{LOGCFL}$ through its correspondence with acyclic conjunctive queries over the tree relations, with a matching $\mathsf{LOGCFL}$-hardness proof.

Key unstated prerequisites needed before this node is ready for formalization:

- The XPath 1.0 data model, contexts and axes as set-to-set functions on a tree.
- Context-value tables and the polynomial dynamic programming algorithm.
- $\mathsf{P}$-completeness of the monotone circuit value problem and $\mathsf{LOGCFL}$-completeness of acyclic conjunctive query evaluation.

## Depends on

- [Data, expression and combined complexity of query evaluation](../data-expression-and-combined-complexity-of-query-evaluation.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Log-space many-one reductions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Proof depends on

- [Data, expression and combined complexity of query evaluation](../data-expression-and-combined-complexity-of-query-evaluation.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Log-space many-one reductions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)

## Sources

- G. Gottlob, C. Koch and R. Pichler, "Efficient algorithms for processing XPath queries", ACM Transactions on Database Systems 30(2) (2005), pp. 444–491, [doi:10.1145/1071610.1071614](https://doi.org/10.1145/1071610.1071614) (the polynomial-time algorithm for XPath 1.0 and the linear-time algorithm for Core XPath).
- G. Gottlob, C. Koch and R. Pichler, "The complexity of XPath query evaluation", Proceedings of the 22nd ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2003), pp. 179–190, [doi:10.1145/773153.773171](https://doi.org/10.1145/773153.773171) (P-completeness of XPath and Core XPath and LOGCFL-completeness of positive Core XPath).
