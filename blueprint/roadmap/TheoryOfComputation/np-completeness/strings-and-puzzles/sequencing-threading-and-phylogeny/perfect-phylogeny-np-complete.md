# PERFECT PHYLOGENY is NP-complete

PERFECT PHYLOGENY is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Bodlaender, Fellows and Warnow (1992), Section 3; Steel (1992).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PERFECT PHYLOGENY belongs to NP](perfect-phylogeny-mem-np.md), and [SAT reduces to PERFECT PHYLOGENY](sat-dec-poly-many-one-red-perfect-phylog.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PERFECT PHYLOGENY as a decision problem](perfect-phylogeny-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PERFECT PHYLOGENY belongs to NP](perfect-phylogeny-mem-np.md)
- [SAT reduces to PERFECT PHYLOGENY](sat-dec-poly-many-one-red-perfect-phylog.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
