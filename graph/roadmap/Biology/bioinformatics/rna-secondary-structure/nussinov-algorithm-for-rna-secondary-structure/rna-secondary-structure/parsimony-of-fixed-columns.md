# Weighted parsimony separates across fixed columns

Fix a finite rooted tree $T=(V,E)$ with leaves $L$ and at least two children at every internal vertex. For each of $m\ge 1$ fixed columns $j$, let $S_j$ be a finite nonempty set of states, $\sigma_j:L\to S_j$ the leaf observations and $d^j_e:S_j\times S_j\to\mathbb R_{\ge 0}$ the cost on each parent-child edge $e$.

Let $X_j$ be the set of extensions $x_j:V\to S_j$ of $\sigma_j$. Suppose that the joint labellings allowed are exactly the tuples in $X_1\times\cdots\times X_m$, and that the joint cost is the sum of their [column labelling costs](weighted-column-parsimony.md) $W_{d^j}(x_j)$. Then

$$\min_{(x_1,\ldots,x_m)\in X_1\times\cdots\times X_m}
\sum_{j=1}^m W_{d^j}(x_j)
=\sum_{j=1}^m \gamma_T(\sigma_j,d^j),$$

where $\gamma_T(\sigma_j,d^j)$ is the minimum cost for column $j$ alone. Choosing any minimizing extension in each column gives an optimal joint labelling, with state vector $(x_1(v),\ldots,x_m(v))$ at vertex $v$. The columns themselves are not being optimized.

## Depends on

- [Finite rooted tree without unary vertices](../../../../phylogenetics/tree-shape-and-balance/tree-balance-metaconcepts/rooted-tree.md)
- [Weighted parsimony cost of one column](weighted-column-parsimony.md)

## Proof depends on

None.

## Sources

- Bielefeld University, *Algorithms for Phylogenetic Reconstructions*, [Summer 2019 lecture notes](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf), Chapter 3, p. 16 (columns and state vectors), and §5.1, p. 27 (total cost, minimization by character and combination of the labellings).
