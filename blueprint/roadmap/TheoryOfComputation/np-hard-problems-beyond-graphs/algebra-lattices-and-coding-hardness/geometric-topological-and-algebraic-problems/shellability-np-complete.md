# SHELLABILITY OF d-DIMENSIONAL COMPLEXES is NP-complete

For every fixed natural number $d \ge 2$, the decision problem SHELLABILITY OF d-DIMENSIONAL COMPLEXES belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHELLABILITY belongs to NP for pure `d`-dimensional complexes, for every fixed `d ≥ 2`](shellability-mem-np.md), and [SAT reduces to SHELLABILITY for pure `d`-dimensional complexes, for every fixed `d ≥ 2`](sat-dec-poly-many-one-red-shellability.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Shellability Dec](shellability-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHELLABILITY belongs to NP for pure `d`-dimensional complexes, for every fixed `d ≥ 2`](shellability-mem-np.md)
- [SAT reduces to SHELLABILITY for pure `d`-dimensional complexes, for every fixed `d ≥ 2`](sat-dec-poly-many-one-red-shellability.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- X. Goaoc, P. Paták, Z. Patáková, M. Tancer and U. Wagner, "Shellability is NP-complete", Journal of the ACM 66 (2019), Article 21, doi:10.1145/3314024 (conference version: SoCG 2018; preprint arXiv:1711.08436).
