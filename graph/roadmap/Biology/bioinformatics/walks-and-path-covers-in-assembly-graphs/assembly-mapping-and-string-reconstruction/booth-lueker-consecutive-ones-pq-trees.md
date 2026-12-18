# Booth-Lueker PQ-tree theorem for the consecutive ones property

Whether the columns of a 0/1 matrix can be ordered so that the ones in every row are consecutive can be decided in time linear in the size of the matrix, using PQ-trees, which represent all valid orderings at once; the same method recognizes interval graphs and tests planarity in linear time.

Let $A$ be an $m\times n$ matrix with entries in $\{0,1\}$ with $f$ entries equal to $1$, specified by its nonzero entries, for example as one list of column indices per row. $A$ has the consecutive ones property for columns if some permutation of its columns makes the ones in every row consecutive. A PQ-tree on the column set is a rooted ordered tree whose leaves are the columns and whose internal nodes are P-nodes (children may be permuted arbitrarily) or Q-nodes (children may only be reversed); its frontier orderings are the leaf orders obtainable by such moves.

**Theorem (Booth–Lueker, 1976).** Under the hypotheses above, there is an algorithm running in time

$$
O(m+n+f)
$$

that decides whether $A$ has the consecutive ones property and, if so, outputs a PQ-tree whose frontier orderings are exactly the column orders making every row consecutive (Theorem 6 of the source). The tree is built by processing rows one at a time with local reduction templates, maintaining the invariant that the current tree represents exactly the orders valid for the rows processed so far. The same paper applies the method to recognize interval graphs and to test planarity in linear time. A dense $m\times n$ input would already cost $mn$ time to read and is not covered by the bound.

## Depends on

- [The consecutive ones property](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/consecutive-ones-matrix-augmentation/has-consecutive-ones.md)

## Proof depends on

- [The consecutive ones property](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/consecutive-ones-matrix-augmentation/has-consecutive-ones.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Consecutive ones property, PQ-trees and their frontier orderings.
2. Row-by-row reduction with templates and its amortized linear running time.
3. Applications to interval graph recognition and planarity testing.

## Sources

- [K. S. Booth and G. S. Lueker, *Testing for the consecutive ones property, interval graphs, and graph planarity using PQ-tree algorithms*, Journal of Computer and System Sciences (1976)](https://doi.org/10.1016/S0022-0000(76)80045-1)
