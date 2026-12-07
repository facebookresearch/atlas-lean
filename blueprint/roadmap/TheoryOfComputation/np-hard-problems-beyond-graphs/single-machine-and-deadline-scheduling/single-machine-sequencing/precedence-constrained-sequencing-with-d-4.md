# PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS is NP-complete

The decision problem PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP](part-02/precedence-constrained-sequencing-with-d-4-2.md), and [SAT reduces to PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS](part-02/sat-dec-poly-many-one-red-precedence-con.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS as a decision problem](precedence-constrained-sequencing-with-d-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP](part-02/precedence-constrained-sequencing-with-d-4-2.md)
- [SAT reduces to PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS](part-02/sat-dec-poly-many-one-red-precedence-con.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MINIMUM PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS (decision version).
- D. Bernstein, M. Rodeh and I. Gertner, "Approximation algorithms for scheduling arithmetic expressions on pipelined machines", J. Algorithms 10 (1989), 120-139, doi:10.1016/0196-6774(89)90027-8 (the problem).
- J. Y.-T. Leung, O. Vornberger and J. D. Witthoff, "On some variants of the bandwidth minimization problem", SIAM J. Comput. 13 (1984), 650-667, doi:10.1137/0213040 (the case of equal delays, `1|prec(l); pᵢ = 1|C_max`, recorded as strongly NP-hard by P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Single machine problems with non-negative time-lags").
