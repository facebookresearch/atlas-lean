# CODE GENERATION ON A ONE-REGISTER MACHINE is NP-complete

The decision problem CODE GENERATION ON A ONE-REGISTER MACHINE belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CODE GENERATION ON A ONE-REGISTER MACHINE belongs to NP](code-generation-on-aone-register-machine-4-2.md), and [SAT reduces to CODE GENERATION ON A ONE-REGISTER MACHINE](sat-dec-poly-many-one-red-code-generatio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CODE GENERATION ON A ONE-REGISTER MACHINE as a decision problem](code-generation-on-aone-register-machine-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CODE GENERATION ON A ONE-REGISTER MACHINE belongs to NP](code-generation-on-aone-register-machine-4-2.md)
- [SAT reduces to CODE GENERATION ON A ONE-REGISTER MACHINE](sat-dec-poly-many-one-red-code-generatio.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), pp. 272-273, problem [PO4] CODE GENERATION ON A ONE-REGISTER MACHINE.
- J. Bruno and R. Sethi, "Code generation for a one-register machine", Journal of the ACM 23 (1976), 502-510, doi:10.1145/321958.321971.
