# MAXIMUM COMPATIBLE CHARACTER SET for binary characters is NP-complete

The decision problem MAXIMUM COMPATIBLE CHARACTER SET for binary characters is NP-complete: it
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Day and Sankoff state the problem for a positive threshold; the language here also accepts
$K = 0$ on well-formed input, by selecting no characters, which does not change its complexity.

Source: Day and Sankoff (1986); Estabrook, Johnson and McMorris (1976).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM COMPATIBLE CHARACTER SET for binary characters belongs to NP](maximum-compatible-binary-characters-mem.md), and [SAT reduces to MAXIMUM COMPATIBLE CHARACTER SET for binary characters](sat-dec-poly-many-one-red-maximum-compat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAXIMUM COMPATIBLE CHARACTER SET for binary characters](maximum-compatible-binary-characters-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM COMPATIBLE CHARACTER SET for binary characters belongs to NP](maximum-compatible-binary-characters-mem.md)
- [SAT reduces to MAXIMUM COMPATIBLE CHARACTER SET for binary characters](sat-dec-poly-many-one-red-maximum-compat.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
