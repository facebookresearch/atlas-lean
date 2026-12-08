# COGRAPH EDGE DELETION is NP-complete

The COGRAPH EDGE DELETION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COGRAPH EDGE DELETION belongs to NP](cograph-edge-deletion-mem-np.md), and [SAT reduces to COGRAPH EDGE DELETION](sat-dec-poly-many-one-red-cograph-edge-d.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COGRAPH EDGE DELETION as a decision problem](cograph-edge-deletion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COGRAPH EDGE DELETION belongs to NP](cograph-edge-deletion-mem-np.md)
- [SAT reduces to COGRAPH EDGE DELETION](sat-dec-poly-many-one-red-cograph-edge-d.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- E. S. El-Mallah and C. J. Colbourn, "The complexity of some edge deletion problems", IEEE Transactions on Circuits and Systems 35 (1988), 354-362, doi:10.1109/31.1748.
- A. Natanzon, R. Shamir and R. Sharan, "Complexity classification of some edge modification problems", Discrete Applied Mathematics 113 (2001), 109-128, doi:10.1016/S0166-218X(00)00391-7.
