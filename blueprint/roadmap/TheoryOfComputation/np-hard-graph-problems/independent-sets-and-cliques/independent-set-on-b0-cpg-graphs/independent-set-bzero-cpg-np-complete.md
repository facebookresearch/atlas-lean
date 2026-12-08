# INDEPENDENT SET on B₀-CPG graphs is NP-complete

The decision problem INDEPENDENT SET on B₀-CPG graphs belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDEPENDENT SET on B₀-CPG graphs belongs to NP](independent-set-bzero-cpg-mem-np.md), and [SAT reduces to INDEPENDENT SET on B₀-CPG graphs](sat-dec-poly-many-one-red-independent-se.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDEPENDENT SET on B₀-CPG graphs as a decision problem](independent-set-bzero-cpgdec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDEPENDENT SET on B₀-CPG graphs belongs to NP](independent-set-bzero-cpg-mem-np.md)
- [SAT reduces to INDEPENDENT SET on B₀-CPG graphs](sat-dec-poly-many-one-red-independent-se.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT20] INDEPENDENT SET, the problem restricted here.
- N. Champseix, E. Galby, A. Munaro and B. Ries, "CPG graphs: Some structural and hardness results", Discrete Applied Mathematics 290 (2021), 17-35, doi:10.1016/j.dam.2020.11.018.
