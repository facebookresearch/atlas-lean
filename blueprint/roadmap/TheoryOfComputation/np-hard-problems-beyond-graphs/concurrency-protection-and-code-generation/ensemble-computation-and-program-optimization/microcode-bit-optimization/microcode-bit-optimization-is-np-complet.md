# MICROCODE BIT OPTIMIZATION is NP-complete

The decision problem [MICROCODE BIT OPTIMIZATION](microcode-bit-optimization-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MICROCODE BIT OPTIMIZATION belongs to NP](microcode-bit-optimization-mem-np.md), and [SAT reduces to MICROCODE BIT OPTIMIZATION](sat-dec-poly-many-one-red-microcode-bit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Microcode Bit Optimization Dec](microcode-bit-optimization-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MICROCODE BIT OPTIMIZATION belongs to NP](microcode-bit-optimization-mem-np.md)
- [SAT reduces to MICROCODE BIT OPTIMIZATION](sat-dec-poly-many-one-red-microcode-bit.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO10] MICROCODE BIT OPTIMIZATION.
- E. L. Robertson, "Microcode bit optimization is NP-complete", IEEE Transactions on Computers C-28 (1979), 316-319, doi:10.1109/TC.1979.1675353.
