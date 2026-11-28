# NON-CONTAINMENT FOR FREE B-SCHEMES is NP-complete

NON-CONTAINMENT FOR FREE B-SCHEMES is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [PO18]; Fortune, Hopcroft, and Schmidt (1978).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [NON-CONTAINMENT FOR FREE B-SCHEMES belongs to NP](non-containment-for-free-bschemes-mem-np.md), and [3SAT reduces to NON-CONTAINMENT FOR FREE B-SCHEMES](sat3-dec-poly-many-one-red-non-containme.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NON-CONTAINMENT FOR FREE B-SCHEMES as a decision problem](non-containment-for-free-bschemes-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [NON-CONTAINMENT FOR FREE B-SCHEMES belongs to NP](non-containment-for-free-bschemes-mem-np.md)
- [3SAT reduces to NON-CONTAINMENT FOR FREE B-SCHEMES](sat3-dec-poly-many-one-red-non-containme.md)
- [3SAT is NP-complete](../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
