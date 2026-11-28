# WORD HOMOMORPHISM is NP-complete

The decision problem [WORD HOMOMORPHISM](word-homomorphism-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [WORD HOMOMORPHISM belongs to NP](word-homomorphism-mem-np.md), and [SAT reduces to WORD HOMOMORPHISM](sat-dec-poly-many-one-red-word-homomorph.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Word Homomorphism Dec](word-homomorphism-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [WORD HOMOMORPHISM belongs to NP](word-homomorphism-mem-np.md)
- [SAT reduces to WORD HOMOMORPHISM](sat-dec-poly-many-one-red-word-homomorph.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Ehrenfeucht and Rozenberg (1979).
