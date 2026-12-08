# SATISFIABILITY OF LTL WITH EVENTUALLY ONLY is NP-complete

The decision problem SATISFIABILITY OF LTL WITH EVENTUALLY ONLY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LTL(F) SATISFIABILITY belongs to NP](ltl-eventually-satisfiability-mem-np.md), and [SAT reduces to LTL(F) SATISFIABILITY](sat-dec-poly-many-one-red-ltl-eventually.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Ltl Eventually Satisfiability Dec](ltl-eventually-satisfiability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LTL(F) SATISFIABILITY belongs to NP](ltl-eventually-satisfiability-mem-np.md)
- [SAT reduces to LTL(F) SATISFIABILITY](sat-dec-poly-many-one-red-ltl-eventually.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. P. Sistla and E. M. Clarke, "The complexity of propositional linear temporal logics", Journal of the ACM 32 (1985), 733-749, doi:10.1145/3828.3837, Theorem 3.5 (ii).
