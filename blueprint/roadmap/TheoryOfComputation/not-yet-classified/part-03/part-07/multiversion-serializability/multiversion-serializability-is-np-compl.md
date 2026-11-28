# MULTIVERSION SERIALIZABILITY is NP-complete

The decision problem [MULTIVERSION SERIALIZABILITY](multiversion-serializability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIVERSION SERIALIZABILITY belongs to NP](multiversion-serializability-mem-np.md), and [SAT reduces to MULTIVERSION SERIALIZABILITY](sat-dec-poly-many-one-red-multiversion-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Multiversion Serializability Dec](multiversion-serializability-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MULTIVERSION SERIALIZABILITY belongs to NP](multiversion-serializability-mem-np.md)
- [SAT reduces to MULTIVERSION SERIALIZABILITY](sat-dec-poly-many-one-red-multiversion-s.md)
- [Cook–Levin theorem](../../../../np-completeness/cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Johnson (1983), problem [5]; Papadimitriou and Kanellakis (1982, 1984).
