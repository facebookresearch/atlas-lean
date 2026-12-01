# HITTING SET with subsets of size at most 2 is NP-complete

The decision problem [HITTING SET with subsets of size at most 2](hitting-set-size-two-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HITTING SET with subsets of size at most 2 belongs to NP](hitting-set-size-two-mem-np.md), and [SAT reduces to HITTING SET with subsets of size at most 2](sat-dec-poly-many-one-red-hitting-set-si.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Hitting Set Size Two Dec](hitting-set-size-two-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HITTING SET with subsets of size at most 2 belongs to NP](hitting-set-size-two-mem-np.md)
- [SAT reduces to HITTING SET with subsets of size at most 2](sat-dec-poly-many-one-red-hitting-set-si.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SP8], comment; Karp (1972), VERTEX COVER.
