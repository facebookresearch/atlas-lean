# BUS OUT is NP-complete

The BUS OUT decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BUS OUT belongs to NP](bus-out-mem-np.md), and [SAT reduces to BUS OUT](sat-dec-poly-many-one-red-bus-out.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BUS OUT as a decision problem](bus-out-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BUS OUT belongs to NP](bus-out-mem-np.md)
- [SAT reduces to BUS OUT](sat-dec-poly-many-one-red-bus-out.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Ishibashi, R. Yoshinaka and A. Shinohara, "BusOut is NP-complete", arXiv:2505.09165 (2025), Section 2 and Theorem 2.
