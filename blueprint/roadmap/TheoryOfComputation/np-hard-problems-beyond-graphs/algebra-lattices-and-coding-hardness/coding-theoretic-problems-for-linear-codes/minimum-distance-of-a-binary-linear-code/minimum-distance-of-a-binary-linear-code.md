# MINIMUM DISTANCE OF A BINARY LINEAR CODE is NP-complete

The decision problem [MINIMUM DISTANCE OF A BINARY LINEAR CODE](minimum-distance-binary-linear-code-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to NP](minimum-distance-binary-linear-code-mem.md), and [SAT reduces to MINIMUM DISTANCE OF A BINARY LINEAR CODE](sat-dec-poly-many-one-red-minimum-distan.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Distance Binary Linear Code Dec](minimum-distance-binary-linear-code-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to NP](minimum-distance-binary-linear-code-mem.md)
- [SAT reduces to MINIMUM DISTANCE OF A BINARY LINEAR CODE](sat-dec-poly-many-one-red-minimum-distan.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS7] DECODING OF LINEAR CODES, comment (the case `y = 0` with a nonzero codeword, listed there as open).
- A. Vardy, "The intractability of computing the minimum distance of a code", IEEE Transactions on Information Theory 43 (1997), 1757-1766, doi:10.1109/18.641542.
