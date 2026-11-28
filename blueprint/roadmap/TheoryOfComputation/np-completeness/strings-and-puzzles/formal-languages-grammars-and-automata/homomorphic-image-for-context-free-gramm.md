# HOMOMORPHIC IMAGE FOR CONTEXT-FREE GRAMMARS is NP-complete

The decision problem [HOMOMORPHIC IMAGE FOR CONTEXT-FREE GRAMMARS](homomorphic-image-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HOMOMORPHIC IMAGE FOR CONTEXT-FREE GRAMMARS belongs to NP](homomorphic-image-mem-np.md), and [SAT reduces to HOMOMORPHIC IMAGE FOR CONTEXT-FREE GRAMMARS](sat-dec-poly-many-one-red-homomorphic-im.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Homomorphic Image Dec](homomorphic-image-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HOMOMORPHIC IMAGE FOR CONTEXT-FREE GRAMMARS belongs to NP](homomorphic-image-mem-np.md)
- [SAT reduces to HOMOMORPHIC IMAGE FOR CONTEXT-FREE GRAMMARS](sat-dec-poly-many-one-red-homomorphic-im.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL11]; Rosenkrantz and Hunt (1985), Theorem 3.2(1).
