# MINIMUM DISJUNCTIVE NORMAL FORM is NP-complete

The decision problem MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP](minimum-disjunctive-normal-form-mem-np.md), and [SAT reduces to MINIMUM DISJUNCTIVE NORMAL FORM](sat-dec-poly-many-one-red-minimum-disjun.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Disjunctive Normal Form Dec](minimum-disjunctive-normal-form-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM DISJUNCTIVE NORMAL FORM belongs to NP](minimum-disjunctive-normal-form-mem-np.md)
- [SAT reduces to MINIMUM DISJUNCTIVE NORMAL FORM](sat-dec-poly-many-one-red-minimum-disjun.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO9] MINIMUM DISJUNCTIVE NORMAL FORM.
- J. F. Gimpel, "A method of producing a Boolean function having an arbitrarily prescribed prime implicant table", IEEE Transactions on Electronic Computers EC-14 (1965), 485-488, doi:10.1109/PGEC.1965.264175.
- E. Allender, L. Hellerstein, P. McCabe, T. Pitassi, and M. Saks, "Minimizing disjunctive normal form formulas and AC⁰ circuits given a truth table", SIAM Journal on Computing 38 (2008), 63-84, doi:10.1137/060664537.
