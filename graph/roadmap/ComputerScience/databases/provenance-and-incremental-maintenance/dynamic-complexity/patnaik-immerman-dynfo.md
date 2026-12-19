# Patnaik-Immerman: dynamic first-order maintenance of graph queries

The dynamic complexity class Dyn-FO, queries maintainable by first-order updates under single-tuple changes, contains undirected reachability, minimum spanning forests, bipartiteness and membership in regular languages.

**Theorem (Patnaik and Immerman, 1997).** Fix a finite universe $U = \{0, \dots, n - 1\}$ with $n \ge 1$, equipped with its linear order, which first-order formulas may use. The input structure starts empty and changes by insertions and deletions of single tuples. A query is in $\mathsf{Dyn}\text{-}\mathsf{FO}$ if there are finitely many auxiliary relations, initialized to the first-order definable values they must have for the empty input structure, and first-order update formulas such that after every change the auxiliary relations are updated by evaluating the formulas on the current input, the previous auxiliary relations and the changed tuple, and the query answer is first-order definable from them. The following are in $\mathsf{Dyn}\text{-}\mathsf{FO}$:

1. reachability in undirected graphs (input: a symmetric edge relation, changed by inserting or deleting an undirected edge);
2. a minimum spanning forest of an undirected graph with edge weights, where the input is a ternary relation $W(x, y, w)$ assigning to each present undirected edge $\{x, y\}$ a weight $w \in U$ compared by the order of $U$, ties broken by the order of the edges, and changes insert or delete one weighted edge;
3. bipartiteness of undirected graphs;
4. membership of a word in a fixed regular language, where the input is a word of length $n$ encoded by one unary predicate per letter on the positions $U$ and a change sets or clears the letter at one position.

## Expansion

For undirected reachability the update program maintains a spanning forest $F$ together with the path relation inside each tree of $F$; an inserted edge between two trees is added to $F$, and when a forest edge is deleted, a first-order formula selects, using the order of $U$ to make a canonical choice, a replacement edge reconnecting the two parts if one exists, and the path relation is recomputed from the old one. For minimum spanning forests the same technique keeps $F$ minimal: an inserted edge replaces the heaviest edge on the forest path between its endpoints when it is lighter, and a deleted forest edge is replaced by the lightest reconnecting edge. Bipartiteness is maintained by keeping, for the forest paths, the parity of their lengths and checking non-forest edges against it. For regular languages, the program maintains, for every pair of positions $i \le j$, the state transformation of a fixed automaton on the factor between them, an element of the finite transition monoid; changing one letter updates all affected factors by composing with the stored transformations.

Key unstated prerequisites needed before this node is ready for formalization:

- The class $\mathsf{Dyn}\text{-}\mathsf{FO}$, its fixed ordered universe and the initialization for the empty input structure.
- Spanning-forest maintenance with canonical replacement edges defined in first-order logic using the order.
- Transition monoids of finite automata for maintaining regular-language membership.

## Depends on

None.

## Proof depends on

- [Emptiness of dynamic programs is undecidable even for small fragments](emptiness-of-dynamic-programs-undecidable.md)

## Sources

- S. Patnaik and N. Immerman, "Dyn-FO: a parallel, dynamic complexity class", Journal of Computer and System Sciences 55(2) (1997), pp. 199–209, [doi:10.1006/jcss.1997.1520](https://doi.org/10.1006/jcss.1997.1520) (the membership results in Dyn-FO for undirected reachability, minimum spanning forests, bipartiteness, acyclic reachability and regular languages).
