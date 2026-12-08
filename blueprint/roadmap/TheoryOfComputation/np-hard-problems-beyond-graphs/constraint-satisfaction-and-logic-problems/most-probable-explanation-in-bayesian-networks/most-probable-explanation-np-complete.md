# MOST PROBABLE EXPLANATION in Bayesian networks is NP-complete

The decision problem MOST PROBABLE EXPLANATION in Bayesian networks is NP-complete: it belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Shimony (1994); Park and Darwiche (2004).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP](most-probable-explanation-mem-np.md), and [SAT reduces to MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks](sat-dec-poly-many-one-red-most-probable.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MOST PROBABLE EXPLANATION in Bayesian networks](most-probable-explanation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks belongs to NP](most-probable-explanation-mem-np.md)
- [SAT reduces to MOST PROBABLE EXPLANATION (D-MPE) in Bayesian networks](sat-dec-poly-many-one-red-most-probable.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
