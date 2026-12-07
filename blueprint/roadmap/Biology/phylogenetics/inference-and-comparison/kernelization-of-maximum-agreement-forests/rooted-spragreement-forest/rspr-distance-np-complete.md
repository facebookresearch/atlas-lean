# rSPR DISTANCE is NP-complete

**rSPR DISTANCE is NP-complete** (Bordewich and Semple 2005, Theorem 1.1 and Corollary 2.2,
by the reduction of Hein, Jiang, Wang and Zhang 1996, Theorem 8): the decision problem "is
`d_rSPR(T₁, T₂) ≤ K`?" is in NP and every NP language reduces to it in polynomial time.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [rSPR DISTANCE belongs to NP](rspr-distance-mem-np.md), and [SAT reduces to rSPR DISTANCE](sat-dec-poly-many-one-red-rspr-distance.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Rspr Distance Dec](rspr-distance-dec.md)
- [NP-complete decision problems](../../../../../TheoryOfComputation/structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [rSPR DISTANCE belongs to NP](rspr-distance-mem-np.md)
- [SAT reduces to rSPR DISTANCE](sat-dec-poly-many-one-red-rspr-distance.md)
- [Cook–Levin theorem](../../../../../TheoryOfComputation/structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../../TheoryOfComputation/np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Bordewich and Semple (2005), Theorem 1.1 and Corollary 2.2.
