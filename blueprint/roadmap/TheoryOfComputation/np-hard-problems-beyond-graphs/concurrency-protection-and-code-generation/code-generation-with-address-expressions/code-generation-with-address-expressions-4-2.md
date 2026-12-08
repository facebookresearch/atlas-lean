# CODE GENERATION WITH ADDRESS EXPRESSIONS with $B = 128$ and $C = 127$ is NP-complete

The CODE GENERATION WITH ADDRESS EXPRESSIONS with B = 128 and C = 127 decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CODE GENERATION WITH ADDRESS EXPRESSIONS with `B = 128` and `C = 127` belongs to NP](code-generation-with-address-expressions-4-3.md), and [SAT reduces to CODE GENERATION WITH ADDRESS EXPRESSIONS with `B = 128` and `C = 127`](sat-dec-poly-many-one-red-code-generatio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CODE GENERATION WITH ADDRESS EXPRESSIONS with B = 128 and C = 127 as a decision problem](code-generation-with-address-expressions-3-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CODE GENERATION WITH ADDRESS EXPRESSIONS with `B = 128` and `C = 127` belongs to NP](code-generation-with-address-expressions-4-3.md)
- [SAT reduces to CODE GENERATION WITH ADDRESS EXPRESSIONS with `B = 128` and `C = 127`](sat-dec-poly-many-one-red-code-generatio.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO7] CODE GENERATION WITH ADDRESS EXPRESSIONS, p. 274, comment: "Remains NP-complete for certain fixed values of B and C, e.g., 128 and 127 (much smaller values also are possible)".
- T. G. Szymanski, "Assembling code for machines with span-dependent instructions", Communications of the ACM 21 (1978), 300-308, doi:10.1145/359460.359474.
