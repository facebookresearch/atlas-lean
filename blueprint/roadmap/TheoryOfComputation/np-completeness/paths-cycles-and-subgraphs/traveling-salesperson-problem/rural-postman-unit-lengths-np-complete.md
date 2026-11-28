# RURAL POSTMAN is NP-complete with unit lengths

RURAL POSTMAN is NP-complete with unit lengths: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [ND27], comment; Lenstra and Rinnooy Kan (1976).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RURAL POSTMAN belongs to NP with unit lengths](rural-postman-unit-lengths-mem-np.md), and [SAT reduces to RURAL POSTMAN with unit lengths](sat-dec-poly-many-one-red-rural-postman.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [RURAL POSTMAN with unit lengths as a decision problem](rural-postman-unit-lengths-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RURAL POSTMAN belongs to NP with unit lengths](rural-postman-unit-lengths-mem-np.md)
- [SAT reduces to RURAL POSTMAN with unit lengths](sat-dec-poly-many-one-red-rural-postman.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
