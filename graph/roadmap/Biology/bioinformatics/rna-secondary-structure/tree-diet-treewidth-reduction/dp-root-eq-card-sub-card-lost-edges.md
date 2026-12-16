# The dynamic program solves Tree-Diet

Let `T` be a rooted tree of bags whose bags
containing each vertex are connected and whose root bag is empty, let `G` be a graph on the
vertex type, let `T` have width `tw` and let `tw' < tw` be a target width. If `b` is a solution
of Tree-Diet for `G` with `d = tw - tw'`, then the dynamic program `dp` with target `tw'`,
evaluated at the root and the coloring of the empty root bag, equals the number of edges of `G`
minus the number of edges lost by `b`.

## Remarks

The source's claims beyond the statement above. In the proof of Theorem 7, Marchand, Ponty and Bulteau take a tree
decomposition $T$ of $G$ with an empty root bag $R$. The entry $c(R, \varnothing)$
gives the maximum number of edges that can remain realizable under a $d$-diet.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, Theorem 7 and its proof.
