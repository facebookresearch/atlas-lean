# RECOGNITION OF B_k-VPG graphs is NP-complete for every fixed `k`

For every `k : ℕ`, the decision problem [RECOGNITION OF B_k-VPG graphs](bk-vpgrecognition-dec.md) at `k` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF B_k-VPG graphs belongs to NP for every fixed `k`](bk-vpgrecognition-mem-np.md), and [SAT reduces to RECOGNITION OF B_k-VPG graphs for every fixed `k`](sat-dec-poly-many-one-red-bk-vpgrecognit.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Bk VPGRecognition Dec](bk-vpgrecognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF B_k-VPG graphs belongs to NP for every fixed `k`](bk-vpgrecognition-mem-np.md)
- [SAT reduces to RECOGNITION OF B_k-VPG graphs for every fixed `k`](sat-dec-poly-many-one-red-bk-vpgrecognit.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Chaplick, Jelínek, Kratochvíl and Vyskočil (2012).
