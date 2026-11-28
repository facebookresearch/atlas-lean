# MINIMUM 3DNF SATISFIABILITY is NP-complete

The decision problem [MINIMUM 3DNF SATISFIABILITY](minimum3-dnf-satisfiability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM 3DNF SATISFIABILITY belongs to NP](minimum3-dnf-satisfiability-mem-np.md), and [SAT reduces to MINIMUM 3DNF SATISFIABILITY](sat-dec-poly-many-one-red-minimum3-dnf-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum3 Dnf Satisfiability Dec](minimum3-dnf-satisfiability-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM 3DNF SATISFIABILITY belongs to NP](minimum3-dnf-satisfiability-mem-np.md)
- [SAT reduces to MINIMUM 3DNF SATISFIABILITY](sat-dec-poly-many-one-red-minimum3-dnf-s.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MINIMUM 3DNF SATISFIABILITY; Garey and Johnson (1979), [LO8] (the case of no satisfied clause); Cook (1971).
