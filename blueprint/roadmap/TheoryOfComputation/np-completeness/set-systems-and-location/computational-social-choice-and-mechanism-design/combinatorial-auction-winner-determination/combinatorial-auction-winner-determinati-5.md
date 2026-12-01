# COMBINATORIAL AUCTION WINNER DETERMINATION is NP-complete

The decision problem [COMBINATORIAL AUCTION WINNER DETERMINATION](combinatorial-auction-winner-determinati-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMBINATORIAL AUCTION WINNER DETERMINATION belongs to NP](combinatorial-auction-winner-determinati-4.md), and [SAT reduces to COMBINATORIAL AUCTION WINNER DETERMINATION](sat-dec-poly-many-one-red-combinatorial.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Combinatorial Auction Winner Determination Dec](combinatorial-auction-winner-determinati-3.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMBINATORIAL AUCTION WINNER DETERMINATION belongs to NP](combinatorial-auction-winner-determinati-4.md)
- [SAT reduces to COMBINATORIAL AUCTION WINNER DETERMINATION](sat-dec-poly-many-one-red-combinatorial.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Rothkopf, Pekeč and Harstad (1998); Sandholm (2002).
