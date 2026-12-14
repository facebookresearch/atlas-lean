# Aho-Sagiv-Ullman: polynomial minimization of simple tableaux

Aho, Sagiv and Ullman identified simple tableaux, select-project-join queries in which a column with a repeated nondistinguished variable has no other repeated symbol, and showed that a minimum equivalent tableau of a simple tableau can be computed in polynomial time.

**Theorem (Aho, Sagiv and Ullman, 1979).** Fix a universal relation scheme $U = \{A_1, \dots, A_n\}$. A *tableau* $T$ consists of a summary row and a finite set of rows. Every entry of a row in column $A_j$ is either the distinguished variable $a_j$ of that column or a nondistinguished variable that occurs only in column $A_j$; no constants occur. The summary row has $a_j$ in the output columns and is blank in the others, and every $a_j$ occurring in the summary also occurs in some row. On a universal relation instance $I$, $T$ defines the relation of the images of the summary under the valuations mapping every row into $I$. A symbol is *repeated* if it occurs in more than one row, and $T$ is *simple* if, for every column in which some nondistinguished variable is repeated, no other symbol of that column is repeated. A *containment mapping* $\theta : T \to T'$ maps symbols of $T$ to symbols of $T'$ column by column, fixes every distinguished variable, and maps each row of $T$ to a row of $T'$; $T$ and $T'$ are equivalent iff containment mappings exist in both directions. Then:

1. if $T'$ is obtained from $T$ by deleting a row $r$, then $T'$ is equivalent to $T$ iff there is a containment mapping $T \to T'$; and every tableau obtained from a simple tableau by deleting rows is simple;
2. there is a polynomial-time algorithm that, given a simple tableau $T$ and a row $r$, decides whether there is a containment mapping from $T$ to $T$ with $r$ deleted;
3. consequently, deleting rows one at a time while some row can be deleted produces, in polynomial time, an equivalent tableau with the minimum number of rows among all tableaux equivalent to $T$, unique up to renaming of nondistinguished variables.

## Expansion

For item 1, the identity maps $T'$ into $T$, so equivalence reduces to a containment mapping $T \to T'$; deleting rows can only decrease the number of rows in which a symbol occurs, so no new repetition arises and simplicity is preserved. For item 2, simplicity forces the image of a row column by column: in a column with a repeated nondistinguished variable, all other symbols occur once and their images are unconstrained, while in the remaining columns only distinguished variables and nonrepeated symbols occur; the existence of a mapping can therefore be decided by a polynomial procedure that, for each row of $T$, computes the rows of $T'$ it may map to consistently with the forced images of repeated symbols. For item 3, a tableau from which no row can be deleted admits no containment mapping into a proper subtableau, so it is a core of $T$, and cores of equivalent tableaux are isomorphic; the result of iterated deletions is therefore minimum and unique up to renaming. The general minimization problem without the simplicity condition is covered by the results on cores of conjunctive queries on main.

Key unstated prerequisites needed before this node is ready for formalization:

- Tableaux over a universal relation scheme, their semantics, and containment mappings fixing distinguished variables.
- The column condition defining simple tableaux and its preservation under row deletion.
- Cores of conjunctive queries and the uniqueness of minimal equivalent tableaux up to isomorphism.

## Depends on

- [Minimizations and cores of conjunctive queries](cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Equivalence of conjunctive queries is NP-complete](remaining-clauses-of-containment-equivalence-and-evaluation.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Minimizations and cores of conjunctive queries](cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Equivalence of conjunctive queries is NP-complete](remaining-clauses-of-containment-equivalence-and-evaluation.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Sources

- A. V. Aho, Y. Sagiv and J. D. Ullman, "Efficient optimization of a class of relational expressions", ACM Transactions on Database Systems 4(4) (1979), pp. 435–454, [doi:10.1145/320107.320112](https://doi.org/10.1145/320107.320112) (definition of simple tableaux and the polynomial-time minimization algorithm for them).
