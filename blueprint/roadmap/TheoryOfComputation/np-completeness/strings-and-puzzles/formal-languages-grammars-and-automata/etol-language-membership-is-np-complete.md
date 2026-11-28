# ETOL LANGUAGE MEMBERSHIP is NP-complete for some fixed grammar, even an `ε`-free TOL grammar

There is a TOL grammar `G` (see [TOLGrammar](tolgrammar.md)) that is [well formed](well-formed-2.md) and [ε-free](epsilon-free.md) such that the decision problem [membership for `G`](membership-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof combines two independent results. [SAT reduces to membership for some fixed well-formed, ε-free TOL grammar](exists-fixed-grammar-sat-reduction.md) exhibits an eligible grammar together with a polynomial-time many-one reduction from SAT to its membership problem, in that direction. [Word membership for every fixed well-formed, ε-free TOL grammar belongs to NP](fixed-grammar-mem-np.md) puts membership in NP for every eligible fixed grammar; it is applied to exactly the grammar the reduction exhibits. NP-hardness of SAT then transfers along the reduction.

## Depends on

- [Epsilon Free](epsilon-free.md)
- [TOLGrammar](tolgrammar.md)
- [Well Formed](well-formed-2.md)
- [Membership Dec](membership-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Word membership for every fixed well-formed, ε-free TOL grammar belongs to NP](fixed-grammar-mem-np.md)
- [SAT reduces to membership for some fixed well-formed, ε-free TOL grammar](exists-fixed-grammar-sat-reduction.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL19], comment; van Leeuwen (1975), Corollary 3.2.
