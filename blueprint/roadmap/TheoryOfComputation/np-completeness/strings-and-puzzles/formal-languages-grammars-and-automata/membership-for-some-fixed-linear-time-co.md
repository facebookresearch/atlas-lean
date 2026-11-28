# Membership for some fixed linear-time context-sensitive grammar is NP-complete

There are a type `N` and a grammar `g : CSGrammar ℕ N` that is `context-sensitive` and [linear-time](is-linear-time.md) such that the decision problem [membership for `g`](membership-dec-2.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof combines two independent results. [SAT reduces to membership for some fixed linear-time context-sensitive grammar](exists-fixed-grammar-sat-reduction-2.md) exhibits an eligible grammar together with a polynomial-time many-one reduction from SAT to its membership problem, in that direction. [Word membership for every fixed linear-time context-sensitive grammar belongs to NP](fixed-grammar-mem-np-2.md) puts membership in NP for every eligible fixed grammar; it is applied to exactly the grammar the reduction exhibits. NP-hardness of SAT then transfers along the reduction.

## Depends on

- [Is Linear Time](is-linear-time.md)
- [Membership Dec](membership-dec-2.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Word membership for every fixed linear-time context-sensitive grammar belongs to NP](fixed-grammar-mem-np-2.md)
- [SAT reduces to membership for some fixed linear-time context-sensitive grammar](exists-fixed-grammar-sat-reduction-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL20], comment; Book (1978).
