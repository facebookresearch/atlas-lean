# EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors is NP-complete

For every `m : ℕ` with `2 ≤ m`, the decision problem [EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors](expected-retrieval-cost-fixed-sectors-de.md) at `m` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors belongs to NP](expected-retrieval-cost-fixed-sectors-me.md), and [SAT reduces to EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors](sat-dec-poly-many-one-red-expected-retri.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Expected Retrieval Cost Fixed Sectors Dec](expected-retrieval-cost-fixed-sectors-de.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors belongs to NP](expected-retrieval-cost-fixed-sectors-me.md)
- [SAT reduces to EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors](sat-dec-poly-many-one-red-expected-retri.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [SR4], comment; Cody and Coffman (1976); for the rational bound, Garey and Johnson (1979), [SP19], comment, through the identity in the module docstring.
