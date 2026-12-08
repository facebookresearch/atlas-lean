# PREFIX REVERSAL DISTANCE FOR BINARY STRINGS is NP-complete

The decision problem PREFIX REVERSAL DISTANCE FOR BINARY STRINGS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PREFIX REVERSAL DISTANCE FOR BINARY STRINGS belongs to NP](pancake-flipping-binary-strings-mem-np.md), and [SAT reduces to PREFIX REVERSAL DISTANCE FOR BINARY STRINGS](sat-dec-poly-many-one-red-pancake-flippi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Pancake Flipping Binary Strings Dec](pancake-flipping-binary-strings-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PREFIX REVERSAL DISTANCE FOR BINARY STRINGS belongs to NP](pancake-flipping-binary-strings-mem-np.md)
- [SAT reduces to PREFIX REVERSAL DISTANCE FOR BINARY STRINGS](sat-dec-poly-many-one-red-pancake-flippi.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Hurkens, L. van Iersel, J. Keijsper, S. Kelk, L. Stougie and J. Tromp, "Prefix reversals on binary and ternary strings", SIAM Journal on Discrete Mathematics 21(3) (2007), 592-611, doi:10.1137/060664252, Theorem 9 (the decision problem binary-PD is NP-complete, by a reduction from 3-PARTITION); preprint arXiv:math/0602456.
