# REYNOLDS COVERING FOR REGULAR GRAMMARS is NP-complete

REYNOLDS COVERING FOR REGULAR GRAMMARS is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [AL11], comment; Hunt and Rosenkrantz (1977).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REYNOLDS COVERING FOR REGULAR GRAMMARS belongs to NP](reynolds-covering-regular-grammars-mem-n.md), and [SAT reduces to REYNOLDS COVERING FOR REGULAR GRAMMARS](sat-dec-poly-many-one-red-reynolds-cover.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [REYNOLDS COVERING FOR REGULAR GRAMMARS as a decision problem](reynolds-covering-regular-grammars-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REYNOLDS COVERING FOR REGULAR GRAMMARS belongs to NP](reynolds-covering-regular-grammars-mem-n.md)
- [SAT reduces to REYNOLDS COVERING FOR REGULAR GRAMMARS](sat-dec-poly-many-one-red-reynolds-cover.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
