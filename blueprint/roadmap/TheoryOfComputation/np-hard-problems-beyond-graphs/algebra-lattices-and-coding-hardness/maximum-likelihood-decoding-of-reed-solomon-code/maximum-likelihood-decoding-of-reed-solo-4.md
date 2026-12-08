# MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES is NP-complete

The decision problem MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Guruswami and Vardy (2005).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES belongs to NP](maximum-likelihood-decoding-of-reed-solo-4-2.md), and [SAT reduces to MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES](sat-dec-poly-many-one-red-maximum-likeli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES](maximum-likelihood-decoding-of-reed-solo-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES belongs to NP](maximum-likelihood-decoding-of-reed-solo-4-2.md)
- [SAT reduces to MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES](sat-dec-poly-many-one-red-maximum-likeli.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
