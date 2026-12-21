# Operation bound for Sankoff's recursion

There is a constant $c$ such that for every finite set $S$ of $k$ states, all observed states $\sigma$ and every tree $t$ with costs and $n$ [leaves](../felsenstein-s-pruning-algorithm/num-leaves.md), the [operation count of Sankoff's recursion](sankoff-op-count.md) satisfies

$$W_S(t) \le c\, k^2\, n.$$

Here $n \ge 1$ for every tree, and $k \ge 1$ because $S$ contains the observed state of each leaf. So computing all of Sankoff's tables by direct minimization takes $O(nk^2)$ operations for one character, for every choice of the edge costs.

## Depends on

- [Operation count of Sankoff's recursion](sankoff-op-count.md)
- [Number of leaves of a tree](../felsenstein-s-pruning-algorithm/num-leaves.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. With its top-down phase included, the algorithm runs in $O(mnk^2)$ time and space for $m$ characters, $n$ leaves and at most $k$ states per character (§5.3, p. 29 of the source below, which writes $\sigma$ for $k$).

Other pages state related results: [Sankoff's algorithm computes the small-parsimony cost](sankoff-eq-inf.md).

## Sources

- *Algorithms for Phylogenetic Reconstructions*, lecture notes, Bielefeld University, summer 2019 version (prefaces by M. Vingron, J. Stoye, H. Luz and R. Wittler), <https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf>, §5.3, p. 29 (processing one node in the bottom-up phase takes $O(k^2)$ steps; $O(mnk^2)$ in total, $\sigma$ there for $k$). The notes present the algorithm for symmetric, edge-independent costs; the step count there does not use the cost values.
