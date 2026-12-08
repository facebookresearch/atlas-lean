# B1-EPG RECOGNITION is NP-complete

The decision problem B1-EPG RECOGNITION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`B₁`-EPG GRAPH RECOGNITION belongs to NP](part-01/b-one-epgrecognition-mem-np.md), and [SAT reduces to `B₁`-EPG GRAPH RECOGNITION](part-01/sat-dec-poly-many-one-red-b-one-epgrecog.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [B One EPGRecognition Dec](b-one-epgrecognition-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`B₁`-EPG GRAPH RECOGNITION belongs to NP](part-01/b-one-epgrecognition-mem-np.md)
- [SAT reduces to `B₁`-EPG GRAPH RECOGNITION](part-01/sat-dec-poly-many-one-red-b-one-epgrecog.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Heldt, K. Knauer and T. Ueckerdt, "Edge-intersection graphs of grid paths: the bend-number", Discrete Applied Mathematics 167 (2014), 144-162, doi:10.1016/j.dam.2013.10.035, Section 7 (arXiv:1009.2861).
