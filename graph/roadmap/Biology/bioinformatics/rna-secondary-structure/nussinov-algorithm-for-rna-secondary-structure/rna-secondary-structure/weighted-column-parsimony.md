# Weighted parsimony cost of one column

Fix a finite rooted tree $T=(V,E)$ with leaf set $L$ and at least two children at each internal vertex. Direct the edges from parent to child. A fixed alignment column gives one observed state $\sigma(\ell)$ at each leaf $\ell\in L$, from a finite nonempty set $S$. Each edge $e$ has a cost function $d_e:S\times S\to\mathbb R_{\ge 0}$.

An extension of the column is a labelling $x:V\to S$ with $x|_L=\sigma$. Its cost and the weighted parsimony cost of the column are respectively

$$W_d(x)=\sum_{e=(u,v)\in E}d_e(x(u),x(v)),\qquad
\gamma_T(\sigma,d)=\min_{x:V\to S,\ x|_L=\sigma} W_d(x).$$

The minimum ranges over the state at the root as well as those at other internal vertices. If the root is the only vertex, its state is prescribed by the column and the cost is the empty sum, zero.

## Depends on

- [Finite rooted tree without unary vertices](../../../../phylogenetics/tree-shape-and-balance/tree-balance-metaconcepts/rooted-tree.md)

## Proof depends on

None.

## Sources

- Bielefeld University, *Algorithms for Phylogenetic Reconstructions*, [Summer 2019 lecture notes](https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf), §§2.2.1 and 2.3.1, pp. 8–9 (rooted trees and branching), Chapter 3, p. 16 (columns as characters), and §5.1, pp. 25–27 (edge costs and the minimization for one character). Costs here are finite nonnegative reals.
