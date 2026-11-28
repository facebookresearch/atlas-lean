# DOMINATING SET IN PENNY GRAPHS is NP-complete

DOMINATING SET IN PENNY GRAPHS is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Clark, Colbourn and Johnson (1990); de Berg et al. (2020); ISGCI (`gc_1381`); Garey and Johnson (1979), [GT2].

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINATING SET IN PENNY GRAPHS belongs to NP](penny-graph-dominating-set-mem-np.md), and [3SAT reduces to DOMINATING SET IN PENNY GRAPHS](sat3-dec-poly-many-one-red-penny-graph-d.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINATING SET IN PENNY GRAPHS as a decision problem](penny-graph-dominating-set-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINATING SET IN PENNY GRAPHS belongs to NP](penny-graph-dominating-set-mem-np.md)
- [3SAT reduces to DOMINATING SET IN PENNY GRAPHS](sat3-dec-poly-many-one-red-penny-graph-d.md)
- [3SAT is NP-complete](../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
