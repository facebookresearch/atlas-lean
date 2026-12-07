# CHORDAL EDGE DELETION is NP-complete

The CHORDAL EDGE DELETION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHORDAL EDGE DELETION belongs to NP](chordal-edge-deletion-mem-np.md), and [SAT reduces to CHORDAL EDGE DELETION](sat-dec-poly-many-one-red-chordal-edge-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CHORDAL EDGE DELETION as a decision problem](chordal-edge-deletion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHORDAL EDGE DELETION belongs to NP](chordal-edge-deletion-mem-np.md)
- [SAT reduces to CHORDAL EDGE DELETION](sat-dec-poly-many-one-red-chordal-edge-d.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Natanzon, R. Shamir and R. Sharan, "Complexity classification of some edge modification problems", Discrete Applied Mathematics 113 (2001), 109-128, doi:10.1016/S0166-218X(00)00391-7, Theorem 3.6.
