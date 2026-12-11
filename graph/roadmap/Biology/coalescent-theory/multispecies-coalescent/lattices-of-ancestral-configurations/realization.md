# Realizations of a gene tree in a species tree

Let $G$ and $S$ be planar rooted binary
trees, a gene tree and a species tree whose leaves carry the same labels, one gene copy per
species. A realization of $G$ in $S$, a coalescent history in the sense of Degnan and Salter,
places each internal node $u$ of $G$ (a coalescence of gene lineages) on a branch of $S$, named by
the address $b(u)$ of the species node at its lower end, the empty address naming the root branch
above the root of $S$, so that (a) the label of every leaf below $u$ in $G$ is the label of a leaf
below the branch $b(u)$ in $S$, and (b) whenever $v$ descends from $u$ in $G$, the branch $b(v)$
lies at or below the branch $b(u)$ in $S$: $b(u)$ is a prefix of $b(v)$.
