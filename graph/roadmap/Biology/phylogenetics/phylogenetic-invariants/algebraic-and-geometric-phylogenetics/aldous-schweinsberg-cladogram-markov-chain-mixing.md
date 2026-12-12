# Aldous-Schweinsberg mixing time of the leaf-removal Markov chain on cladograms

The Markov chain on unrooted binary trees that removes a uniformly random leaf and reattaches it to a uniformly random edge has relaxation time of order the square of the number of leaves.

For $n\ge4$ let $\mathcal T_n$ be the set of unrooted binary trees (cladograms) with leaf set $[n]$, of size $(2n-5)!!$. One step of the chain picks a leaf uniformly at random, deletes it together with its pendant edge (suppressing the resulting degree-two vertex), and reattaches it to an edge of the remaining tree chosen uniformly at random. The chain is reversible with uniform stationary law; let $\tau_n$ be its relaxation time, the inverse spectral gap.

**Theorem (Aldous, 2000; Schweinsberg, 2002).** Under the hypotheses above there are absolute constants $0<c\le C<\infty$ with

$$
c\,n^2\le\tau_n\le C\,n^2\qquad\text{for all }n\ge4 .
$$

Aldous established the lower bound of order $n^2$ and an upper bound of order $n^3$ by coupling and conjectured order $n^2$; Schweinsberg proved the matching upper bound.

## Depends on

- [The number of unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-unrooted-binary-tree.md)

## Proof depends on

- [The number of unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-unrooted-binary-tree.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Leaf prune-and-regraft chain on cladograms and its uniform stationary law.
2. Coupling/canonical-path arguments for mixing (Aldous O(n^3)).
3. Schweinsberg's O(n^2) relaxation-time bound via a refined coupling.

## Sources

- [J. Schweinsberg, *An O(n^2) bound for the relaxation time of a Markov chain on cladograms*, Random Structures & Algorithms (2002)](https://doi.org/10.1002/rsa.1029)
- D. J. Aldous, *Mixing time for a Markov chain on cladograms*, Combinatorics, Probability and Computing 9 (2000), 191-204.
