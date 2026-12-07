# Fitch characterization of persistent characters

This page asks how the persistence of a binary character on a rooted binary phylogenetic tree relates to its Fitch parsimony score and to the state sets that the first phase of the Fitch algorithm assigns to the vertices of the tree.

**Setting.** Let $T$ be a rooted binary phylogenetic tree on $X=\{1,\dots,n\}$ with root $\rho$, augmented by a *root edge* $\rho'\rho$ whose extra endpoint $\rho'$ has state $0$. A binary character $f:X\to\{0,1\}$ is *persistent* on $T$ if some assignment of states to all vertices extending $f$ uses at most one $0\to1$ change followed by at most one $1\to0$ change (edges directed away from $\rho'$). An *extension* of $f$ is an assignment of states to all vertices that agrees with $f$ on the leaves, and its *changing number* is the number of edges whose two endpoints get different states. Let $l(f,T)$ be the Fitch parsimony score of $f$ on $T$ (root edge ignored), that is, the least changing number on $T$ of an extension of $f$.

The *first phase of the Fitch algorithm* gives each leaf $i$ the set $\{f(i)\}$. Then, going from the leaves to the root, it gives each inner vertex whose two children have sets $A$ and $B$ the set $A\ast B$, which is $A\cap B$ if this set is non-empty and $A\cup B$ otherwise. The score $l(f,T)$ is the number of times the union is taken. A vertex *receives the union set* $\{0,1\}$ when it gets $\{0,1\}$ as the union of $\{0\}$ and $\{1\}$. The sets assigned by this phase are the *Fitch sets* of the vertices. A vertex $u$ is an *ancestor* of a vertex $w$ if $u$ lies on the path from $\rho$ to $w$, and $u$ is *non-adjacent* to $w$ if no edge joins them.

**Theorem.** If $l(f,T)>2$ then $f$ is not persistent; if $l(f,T)\le 1$ then $f$ is persistent; for $l(f,T)=2$ persistence is decided by the two vertices that receive the union set $\{0,1\}$ in the first phase of the Fitch algorithm (one must be a non-adjacent ancestor of the other, with conditions on their Fitch sets).

## Depends on

- [Fitch's algorithm computes the small-parsimony score](../../../likelihood-and-parsimony/small-parsimony-problem/fitch-score-eq.md)

## Proof depends on

- [Uniqueness of minimal persistent extensions](uniqueness-of-minimal-persistent-extensions.md)

## Sources

- K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*, arXiv:1802.02520 (2018). <https://doi.org/10.48550/arXiv.1802.02520> Theorem 1. Published version: Advances in Applied Mathematics 119 (2020) 102046, <https://doi.org/10.1016/j.aam.2020.102046>.
