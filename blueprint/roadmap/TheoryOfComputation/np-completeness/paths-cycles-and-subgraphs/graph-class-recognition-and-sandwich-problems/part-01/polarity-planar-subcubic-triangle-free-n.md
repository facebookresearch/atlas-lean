# POLARITY ON PLANAR TRIANGLE-FREE GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

POLARITY ON PLANAR TRIANGLE-FREE GRAPHS OF MAXIMUM DEGREE 3 is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Le and Nevries (2014); ISGCI, class `gc_1274`, problem Polarity.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [POLARITY ON PLANAR TRIANGLE-FREE GRAPHS OF MAXIMUM DEGREE 3 belongs to NP](../part-04/polarity-planar-subcubic-triangle-free-m.md), and [SAT reduces to POLARITY ON PLANAR TRIANGLE-FREE GRAPHS OF MAXIMUM DEGREE 3](../part-04/sat-dec-poly-many-one-red-polarity-plana.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [POLARITY ON PLANAR TRIANGLE-FREE GRAPHS OF MAXIMUM DEGREE 3 as a decision problem](polarity-planar-subcubic-triangle-free-d.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [POLARITY ON PLANAR TRIANGLE-FREE GRAPHS OF MAXIMUM DEGREE 3 belongs to NP](../part-04/polarity-planar-subcubic-triangle-free-m.md)
- [SAT reduces to POLARITY ON PLANAR TRIANGLE-FREE GRAPHS OF MAXIMUM DEGREE 3](../part-04/sat-dec-poly-many-one-red-polarity-plana.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
