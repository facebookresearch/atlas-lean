# Fitch's top-down labeling

Let $S$ be a finite set of states, $\sigma$ observed states and $t$ a [tree](../felsenstein-s-pruning-algorithm/tree.md) (its edge weights are ignored). For a subtree $u$ of $t$, write $F(u)$ for the set returned by [Fitch's algorithm](fitch.md) on $u$. Fix a choice function $\mathrm{ch}$ from the subsets of $S$ to $S$ with $\mathrm{ch}(A) \in A$ for every nonempty $A \subseteq S$ (its value on the empty set is arbitrary).

Given a state $s$ at the root of $t$, Fitch's top-down labeling $\ell(t, s)$ is the [labeling](../felsenstein-s-pruning-algorithm/labeling.md) of the non-root nodes of $t$ defined recursively:

- for a leaf, $\ell(t, s)$ is the empty labeling;
- for an internal node with children $l$ and $r$, the child $l$ receives the state $a_l = s$ if $s \in F(l)$ and $a_l = \mathrm{ch}(F(l))$ otherwise, together with the labeling $\ell(l, a_l)$ of its subtree; the child $r$ receives $a_r$ and $\ell(r, a_r)$ in the same way.

Fitch's root state is $\mathrm{ch}(F(t))$, and Fitch's labeling of $t$ is $\ell(t, \mathrm{ch}(F(t)))$.

## Depends on

- [Rooted binary tree with transition weights](../felsenstein-s-pruning-algorithm/tree.md)
- [Labeling of the non-root nodes of a tree](../felsenstein-s-pruning-algorithm/labeling.md)
- [Fitch's algorithm](fitch.md)

## Proof depends on

None.

## Sources

- *Algorithms for Phylogenetic Reconstructions*, lecture notes, Bielefeld University, summer 2019 version (prefaces by M. Vingron, J. Stoye, H. Luz and R. Wittler), <https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf>, §5.2, p. 28, step 2 (top-down refinement: the root takes any state of its candidate set; a child takes its parent's state if that state lies in the child's candidate set, and otherwise any state of its set). The choice function $\mathrm{ch}$ is this page's convention for the arbitrary choices.
- Y. Inbar and T. Hartman (scribes; lecturer R. Shamir), *Algorithms for Molecular Biology*, Lecture 8, Tel Aviv University, December 18, 2000, based on a scribe by G. Shavit and C. Linhart (January 31, 1999), section "Small Parsimony", step 2 of Fitch's algorithm. <https://www.cs.tau.ac.il/~rshamir/algmb/00/scribe00/html/lec08/node7.html>
