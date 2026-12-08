# NON-TAUTOLOGY OF 3DNF is NP-complete

The NON-TAUTOLOGY OF 3DNF decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NON-TAUTOLOGY OF 3DNF belongs to NP](non-tautology3-dnf-mem-np.md), and [SAT reduces to NON-TAUTOLOGY OF 3DNF](sat-dec-poly-many-one-red-non-tautology3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NON-TAUTOLOGY OF 3DNF as a decision problem](non-tautology3-dnf-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NON-TAUTOLOGY OF 3DNF belongs to NP](non-tautology3-dnf-mem-np.md)
- [SAT reduces to NON-TAUTOLOGY OF 3DNF](sat-dec-poly-many-one-red-non-tautology3.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO8] NON-TAUTOLOGY, comment: remains NP-complete for E in disjunctive normal form with three literals per disjunct.
- S. A. Cook, "The complexity of theorem-proving procedures", Proceedings of the 3rd Annual ACM Symposium on Theory of Computing (1971), 151-158, doi:10.1145/800157.805047.
