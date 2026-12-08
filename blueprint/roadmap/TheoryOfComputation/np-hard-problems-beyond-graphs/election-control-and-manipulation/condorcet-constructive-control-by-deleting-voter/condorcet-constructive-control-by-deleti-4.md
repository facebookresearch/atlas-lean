# CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS is NP-complete

The CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS belongs to NP](condorcet-constructive-control-by-deleti-4-2.md), and [SAT reduces to CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS](sat-dec-poly-many-one-red-condorcet-cons.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS as a decision problem](condorcet-constructive-control-by-deleti-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS belongs to NP](condorcet-constructive-control-by-deleti-4-2.md)
- [SAT reduces to CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS](sat-dec-poly-many-one-red-condorcet-cons.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. J. Bartholdi III, C. A. Tovey, and M. A. Trick, "How hard is it to control an election?", Mathematical and Computer Modelling 16 (1992), 27-40, doi:10.1016/0895-7177(92)90085-Y.
- E. Hemaspaandra, L. A. Hemaspaandra, and J. Rothe, "Anyone but him: The complexity of precluding an alternative", Proceedings of the 20th National Conference on Artificial Intelligence (AAAI 2005), 95-101 (Table 1 records the Bartholdi-Tovey-Trick result).
