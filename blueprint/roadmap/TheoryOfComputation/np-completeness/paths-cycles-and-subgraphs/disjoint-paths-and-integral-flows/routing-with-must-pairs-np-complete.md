# ROUTING WITH MUST PAIRS is NP-complete

ROUTING WITH MUST PAIRS is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Johnson, NP-completeness column (1982), problem [2]; Ntafos and Hakimi (1979).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ROUTING WITH MUST PAIRS belongs to NP](routing-with-must-pairs-mem-np.md), and [3SAT reduces to ROUTING WITH MUST PAIRS](sat3-dec-poly-many-one-red-routing-with.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ROUTING WITH MUST PAIRS as a decision problem](routing-with-must-pairs-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ROUTING WITH MUST PAIRS belongs to NP](routing-with-must-pairs-mem-np.md)
- [3SAT reduces to ROUTING WITH MUST PAIRS](sat3-dec-poly-many-one-red-routing-with.md)
- [3SAT is NP-complete](../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
