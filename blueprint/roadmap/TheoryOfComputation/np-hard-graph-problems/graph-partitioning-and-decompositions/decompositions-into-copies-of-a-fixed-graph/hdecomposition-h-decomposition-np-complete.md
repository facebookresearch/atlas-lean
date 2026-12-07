# H-DECOMPOSITION is NP-complete for every fixed H with a connected component of at least three edges

For every graph $H$ given by a simple edge list on $\{0, \dots, m - 1\}$ such that some connected component of $H$ has at least three edges, the following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a simple graph $G$ on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without repeated edges (in either orientation) or loops, decide whether the edge set of $G$ can be partitioned into the edge sets of copies of $H$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [H-DECOMPOSITION belongs to NP for every fixed `H` with a connected component of at least three edges](h-decomposition-mem-np.md), and [SAT reduces to H-DECOMPOSITION for every fixed `H` with a connected component of at least three edges](sat-dec-poly-many-one-red-h-decompositio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [H-DECOMPOSITION as a decision problem](hdecomposition-h-decomposition-dec.md)
- [Patterns with a component of at least three edges](hdecomposition-valid-pattern.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [H-DECOMPOSITION belongs to NP for every fixed `H` with a connected component of at least three edges](h-decomposition-mem-np.md)
- [SAT reduces to H-DECOMPOSITION for every fixed `H` with a connected component of at least three edges](sat-dec-poly-many-one-red-h-decompositio.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Dor and M. Tarsi, "Graph decomposition is NP-complete: a complete proof of Holyer's conjecture", SIAM Journal on Computing 26 (1997), 1166-1187, doi:10.1137/S0097539792229507.
