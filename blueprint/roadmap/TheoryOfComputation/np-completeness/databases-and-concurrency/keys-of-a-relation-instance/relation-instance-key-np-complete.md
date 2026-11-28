# KEY OF A RELATION INSTANCE is NP-complete

KEY OF A RELATION INSTANCE is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Beeri, Dowd, Fagin and Statman (1984).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [KEY OF A RELATION INSTANCE belongs to NP](relation-instance-key-mem-np.md), and [SAT reduces to KEY OF A RELATION INSTANCE](sat-dec-poly-many-one-red-relation-insta.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [KEY OF A RELATION INSTANCE as a decision problem](relation-instance-key-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [KEY OF A RELATION INSTANCE belongs to NP](relation-instance-key-mem-np.md)
- [SAT reduces to KEY OF A RELATION INSTANCE](sat-dec-poly-many-one-red-relation-insta.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
