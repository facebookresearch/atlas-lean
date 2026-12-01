# EVOLOMINO is NP-complete

The decision problem EVOLOMINO belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EVOLOMINO belongs to NP](evolomino-mem-np.md), and [3SAT reduces to EVOLOMINO](sat3-dec-poly-many-one-red-evolomino.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Evolomino Dec](evolomino-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EVOLOMINO belongs to NP](evolomino-mem-np.md)
- [3SAT reduces to EVOLOMINO](sat3-dec-poly-many-one-red-evolomino.md)
- [3SAT is NP-complete](../../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. V. Nikolaev, "Evolomino is NP-complete", arXiv:2503.07611 (2025), Sections 1 and 2.
- puzzle rules: Nikoli Co., Ltd., "Evolomino", https://www.nikoli.co.jp/en/puzzles/evolomino/.
