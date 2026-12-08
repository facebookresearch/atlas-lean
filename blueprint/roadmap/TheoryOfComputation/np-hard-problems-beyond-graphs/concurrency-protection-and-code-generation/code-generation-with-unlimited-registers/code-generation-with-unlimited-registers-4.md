# CODE GENERATION WITH UNLIMITED REGISTERS is NP-complete

The CODE GENERATION WITH UNLIMITED REGISTERS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CODE GENERATION WITH UNLIMITED REGISTERS belongs to NP](code-generation-with-unlimited-registers-4-2.md), and [SAT reduces to CODE GENERATION WITH UNLIMITED REGISTERS](sat-dec-poly-many-one-red-code-generatio.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CODE GENERATION WITH UNLIMITED REGISTERS as a decision problem](code-generation-with-unlimited-registers-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CODE GENERATION WITH UNLIMITED REGISTERS belongs to NP](code-generation-with-unlimited-registers-4-2.md)
- [SAT reduces to CODE GENERATION WITH UNLIMITED REGISTERS](sat-dec-poly-many-one-red-code-generatio.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), p. 273, problem [PO5] CODE GENERATION WITH UNLIMITED REGISTERS.
- A. V. Aho, S. C. Johnson, and J. D. Ullman, "Code generation for expressions with common subexpressions", Journal of the ACM 24 (1977), 146-160, doi:10.1145/321992.322001.
