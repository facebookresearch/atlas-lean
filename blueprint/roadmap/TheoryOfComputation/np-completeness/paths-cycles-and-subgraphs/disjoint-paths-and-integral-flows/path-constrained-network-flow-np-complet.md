# PATH CONSTRAINED NETWORK FLOW is NP-complete

PATH CONSTRAINED NETWORK FLOW is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [ND34] (Prömel, 1978).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATH CONSTRAINED NETWORK FLOW belongs to NP](path-constrained-network-flow-mem-np.md), and [3SAT reduces to PATH CONSTRAINED NETWORK FLOW](sat3-dec-poly-many-one-red-path-constrai.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATH CONSTRAINED NETWORK FLOW as a decision problem](path-constrained-network-flow-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATH CONSTRAINED NETWORK FLOW belongs to NP](path-constrained-network-flow-mem-np.md)
- [3SAT reduces to PATH CONSTRAINED NETWORK FLOW](sat3-dec-poly-many-one-red-path-constrai.md)
- [3SAT is NP-complete](../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
