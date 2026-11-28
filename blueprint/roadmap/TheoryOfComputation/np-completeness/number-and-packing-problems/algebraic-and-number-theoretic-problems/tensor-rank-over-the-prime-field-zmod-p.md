# TENSOR RANK over the prime field `ZMod p` is NP-complete, for every prime `p`

For every `p : ℕ` with `p.Prime`, the decision problem [TENSOR RANK over the prime field `ZMod p`](tensor-rank-prime-field-dec.md) at `p` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TENSOR RANK over the prime field `ZMod p` belongs to NP, for every prime `p`](tensor-rank-prime-field-mem-np.md), and [SAT reduces to TENSOR RANK over the prime field `ZMod p` , for every prime `p`](sat-dec-poly-many-one-red-tensor-rank-pr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Tensor Rank Prime Field Dec](tensor-rank-prime-field-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TENSOR RANK over the prime field `ZMod p` belongs to NP, for every prime `p`](tensor-rank-prime-field-mem-np.md)
- [SAT reduces to TENSOR RANK over the prime field `ZMod p` , for every prime `p`](sat-dec-poly-many-one-red-tensor-rank-pr.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Håstad (1990); Hillar and Lim (2013), Section 8.
