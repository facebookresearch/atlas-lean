# DOSUN-FUWARI is NP-complete

The decision problem DOSUN-FUWARI belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOSUN-FUWARI belongs to NP](dosun-fuwari-mem-np.md), and [SAT reduces to DOSUN-FUWARI](sat-dec-poly-many-one-red-dosun-fuwari.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOSUN-FUWARI as a decision problem](dosun-fuwari-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOSUN-FUWARI belongs to NP](dosun-fuwari-mem-np.md)
- [SAT reduces to DOSUN-FUWARI](sat-dec-poly-many-one-red-dosun-fuwari.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Iwamoto and T. Ibusuki, "Dosun-Fuwari is NP-complete", Journal of Information Processing 26 (2018), 358-361, doi:10.2197/ipsjjip.26.358.
