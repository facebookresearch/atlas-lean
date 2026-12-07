# k-CHINESE POSTMAN is NP-complete

The decision problem k-CHINESE POSTMAN is NP-complete: it belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: Crescenzi and Kann, MINIMUM K-CHINESE POSTMAN PROBLEM; Frederickson, Hecht and Kim
(1978).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [k-CHINESE POSTMAN belongs to NP](k-chinese-postman-mem-np.md), and [SAT reduces to k-CHINESE POSTMAN](sat-dec-poly-many-one-red-k-chinese-post.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem k-CHINESE POSTMAN](k-chinese-postman-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [k-CHINESE POSTMAN belongs to NP](k-chinese-postman-mem-np.md)
- [SAT reduces to k-CHINESE POSTMAN](sat-dec-poly-many-one-red-k-chinese-post.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
