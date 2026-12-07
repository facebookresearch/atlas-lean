# IWD-STRATEGY-ELIMINATION (eliminability by iterated weak dominance) is NP-complete

The decision problem IWD-STRATEGY-ELIMINATION (eliminability by iterated weak dominance) is
NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Conitzer and Sandholm (2005), Theorem 1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [IWD-STRATEGY-ELIMINATION belongs to NP (two players, dominance by pure strategies)](iterated-weak-dominance-mem-np.md), and [SAT reduces to IWD-STRATEGY-ELIMINATION (two players, dominance by pure strategies)](sat-dec-poly-many-one-red-iterated-weak.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem IWD-STRATEGY-ELIMINATION (eliminability by iterated weak dominance)](iterated-weak-dominance-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [IWD-STRATEGY-ELIMINATION belongs to NP (two players, dominance by pure strategies)](iterated-weak-dominance-mem-np.md)
- [SAT reduces to IWD-STRATEGY-ELIMINATION (two players, dominance by pure strategies)](sat-dec-poly-many-one-red-iterated-weak.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
