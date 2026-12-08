# SHORT SYNCHRONIZING WORD is NP-complete

The decision problem SHORT SYNCHRONIZING WORD belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SHORT SYNCHRONIZING WORD belongs to NP](short-synchronizing-word-mem-np.md), and [SAT reduces to SHORT SYNCHRONIZING WORD](sat-dec-poly-many-one-red-short-synchron.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Short Synchronizing Word Dec](short-synchronizing-word-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SHORT SYNCHRONIZING WORD belongs to NP](short-synchronizing-word-mem-np.md)
- [SAT reduces to SHORT SYNCHRONIZING WORD](sat-dec-poly-many-one-red-short-synchron.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. Eppstein, "Reset sequences for monotonic automata", SIAM Journal on Computing 19(3) (1990), 500-510, doi:10.1137/0219033, Theorem 8 (given an automaton and an integer `m`, deciding whether the automaton has a reset sequence of length at most `m` is NP-complete).
