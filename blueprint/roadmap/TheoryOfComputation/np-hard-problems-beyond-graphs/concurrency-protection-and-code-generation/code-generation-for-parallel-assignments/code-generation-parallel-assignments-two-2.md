# CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands is NP-complete

The CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands belongs to NP](code-generation-parallel-assignments-two-2-2.md), and [SAT reduces to CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands](sat-dec-poly-many-one-red-code-generatio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands as a decision problem](code-generation-parallel-assignments-two.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands belongs to NP](code-generation-parallel-assignments-two-2-2.md)
- [SAT reduces to CODE GENERATION FOR PARALLEL ASSIGNMENTS with at most two operands](sat-dec-poly-many-one-red-code-generatio.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO6] CODE GENERATION FOR PARALLEL ASSIGNMENTS, comment ("Remains NP-complete even if each $B_i$ satisfies $|B_i| \le 2$").
- R. Sethi, "A note on implementing parallel assignment instructions", Information Processing Letters 2 (1973), 91-95, doi:10.1016/0020-0190(73)90024-0.
