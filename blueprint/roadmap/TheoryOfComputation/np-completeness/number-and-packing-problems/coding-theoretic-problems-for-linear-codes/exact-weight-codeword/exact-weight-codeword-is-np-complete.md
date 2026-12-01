# EXACT-WEIGHT CODEWORD is NP-complete

The decision problem [EXACT-WEIGHT CODEWORD](exact-weight-codeword-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXACT-WEIGHT CODEWORD belongs to NP](exact-weight-codeword-mem-np.md), and [SAT reduces to EXACT-WEIGHT CODEWORD](sat-dec-poly-many-one-red-exact-weight-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Exact Weight Codeword Dec](exact-weight-codeword-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXACT-WEIGHT CODEWORD belongs to NP](exact-weight-codeword-mem-np.md)
- [SAT reduces to EXACT-WEIGHT CODEWORD](sat-dec-poly-many-one-red-exact-weight-c.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MS7]; Berlekamp, McEliece, and van Tilborg (1978).
