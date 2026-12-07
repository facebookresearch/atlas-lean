# ADDITION CHAIN FOR A SEQUENCE is NP-complete

The decision problem ADDITION CHAIN FOR A SEQUENCE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ADDITION CHAIN FOR A SEQUENCE belongs to NP](addition-chain-sequence-mem-np.md), and [SAT reduces to ADDITION CHAIN FOR A SEQUENCE](sat-dec-poly-many-one-red-addition-chain.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ADDITION CHAIN FOR A SEQUENCE as a decision problem](addition-chain-sequence-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ADDITION CHAIN FOR A SEQUENCE belongs to NP](addition-chain-sequence-mem-np.md)
- [SAT reduces to ADDITION CHAIN FOR A SEQUENCE](sat-dec-poly-many-one-red-addition-chain.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Downey, B. Leong and R. Sethi, "Computing sequences with addition chains", SIAM Journal on Computing 10 (1981), 638-646, doi:10.1137/0210047.
