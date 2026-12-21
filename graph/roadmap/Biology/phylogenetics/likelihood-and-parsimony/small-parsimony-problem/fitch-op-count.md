# Operation count of Fitch's algorithm

Let $S$ be a finite set of $k$ states, $\sigma$ observed states, $\mathrm{ch}$ a choice function as on the page [Fitch's top-down labeling](fitch-labeling.md) and $t$ a [tree](../felsenstein-s-pruning-algorithm/tree.md); write $F(u)$ for the set returned by [Fitch's algorithm](fitch.md) on a subtree $u$. The operation count of Fitch's algorithm counts, under the following cost model, the operations of its bottom-up phase (computing $F$ and the count) and of its top-down phase (computing [Fitch's top-down labeling](fitch-labeling.md)). Cost model: state sets are stored as arrays of $k$ bits indexed by $S$; forming a singleton set, intersecting two sets, testing a set for emptiness, taking the union of two sets and choosing an element of a nonempty set cost $k$ operations each; testing whether a given state lies in a set costs $1$; adding two counts costs $1$; nothing else costs anything.

- The bottom-up count is $B(t) = k$ for a leaf; for an internal node with children $l$ and $r$ it is $B(t) = B(l) + B(r) + 2k + 1$ if $F(l) \cap F(r) \ne \emptyset$, and $B(t) = B(l) + B(r) + 3k + 2$ otherwise.
- The top-down count $D(t, s)$, for a state $s$ at the root, is $0$ for a leaf; for an internal node with children $l$ and $r$ it is
  $D(t, s) = D(l, a_l) + D(r, a_r) + c_l + c_r$, where $a_l$ and $a_r$ are the children's states in $\ell(t, s)$, $c_l = 1$ if $s \in F(l)$ and $c_l = 1 + k$ otherwise, and $c_r$ likewise.
- The operation count is $W_F(t) = B(t) + k + D(t, \mathrm{ch}(F(t)))$, the middle term paying for the choice of the root state.

## Depends on

- [Rooted binary tree with transition weights](../felsenstein-s-pruning-algorithm/tree.md)
- [Fitch's algorithm](fitch.md)
- [Fitch's top-down labeling](fitch-labeling.md)

## Proof depends on

None.

## Sources

- *Algorithms for Phylogenetic Reconstructions*, lecture notes, Bielefeld University, summer 2019 version (prefaces by M. Vingron, J. Stoye, H. Luz and R. Wittler), <https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf>, §5.2, pp. 28–29 (the two phases, a traversal of $O(n)$ steps with $O(k)$ time per node, $k$ the number of states, written $\sigma$ there). The exact cost model and the operation count are this page's convention.
- CPSC 536A lecture notes, University of British Columbia, 6 February 2001, section "Fitch's Algorithm": the bottom-up recursion that returns a set and a count. <https://www.cs.ubc.ca/labs/algorithms/Courses/CPSC536A-01/Class10/class10-notes.html>
