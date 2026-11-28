# PURE-k-DIR GRAPH RECOGNITION is NP-complete for every fixed `k ≥ 2`

PURE-k-DIR GRAPH RECOGNITION is NP-complete for every fixed `k ≥ 2`: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution (for each admissible value of the fixed parameter) lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Kratochvíl and Matoušek (1989), Theorem 1; Kratochvíl (1994) for `k = 2`; membership in NP: Kratochvíl and Matoušek (1994).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PURE-k-DIR GRAPH RECOGNITION belongs to NP for every fixed `k ≥ 2`](pure-kdir-graph-recognition-mem-np.md), and [SAT reduces to PURE-k-DIR GRAPH RECOGNITION for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-pure-kdir-grap.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PURE-k-DIR GRAPH RECOGNITION as a decision problem](pure-kdir-graph-recognition-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PURE-k-DIR GRAPH RECOGNITION belongs to NP for every fixed `k ≥ 2`](pure-kdir-graph-recognition-mem-np.md)
- [SAT reduces to PURE-k-DIR GRAPH RECOGNITION for every fixed `k ≥ 2`](sat-dec-poly-many-one-red-pure-kdir-grap.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
