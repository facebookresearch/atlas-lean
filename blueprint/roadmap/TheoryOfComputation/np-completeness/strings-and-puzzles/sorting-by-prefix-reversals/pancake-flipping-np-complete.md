# SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING) is NP-complete

SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING) is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Bulteau, Fertin and Rusu (2015), Theorem 2.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING) belongs to NP](pancake-flipping-mem-np.md), and [3SAT reduces to SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING)](sat3-dec-poly-many-one-red-pancake-flipp.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING) as a decision problem](pancake-flipping-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING) belongs to NP](pancake-flipping-mem-np.md)
- [3SAT reduces to SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING)](sat3-dec-poly-many-one-red-pancake-flipp.md)
- [3SAT is NP-complete](../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
