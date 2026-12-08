# CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with $B = 31$ is NP-complete

The CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with B = 31 decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with `B = 31` belongs to NP](code-generation-unfixed-variable-locatio-4-3.md), and [SAT reduces to CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with `B = 31`](sat-dec-poly-many-one-red-code-generatio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with B = 31 as a decision problem](code-generation-unfixed-variable-locatio-3-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with `B = 31` belongs to NP](code-generation-unfixed-variable-locatio-4-3.md)
- [SAT reduces to CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS with `B = 31`](sat-dec-poly-many-one-red-code-generatio.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO8] CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS, p. 274, comment: "Remains NP-complete even for certain fixed values of B, e.g., B = 31" (reference [Robertson, 1977]: E. L. Robertson, "Code generation for short/long address machines", technical report, 1977; not available, the result and its attribution are those recorded by Garey and Johnson).
- journal version: E. L. Robertson, "Code generation and storage allocation for machines with span-dependent instructions", ACM Transactions on Programming Languages and Systems 1 (1979), 71-83, doi:10.1145/357062.357067.
