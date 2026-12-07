# COMBINATORIAL AUCTION WINNER DETERMINATION is NP-complete

The decision problem [COMBINATORIAL AUCTION WINNER DETERMINATION](combinatorial-auction-winner-determinati-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COMBINATORIAL AUCTION WINNER DETERMINATION belongs to NP](combinatorial-auction-winner-determinati-4.md), and [SAT reduces to COMBINATORIAL AUCTION WINNER DETERMINATION](sat-dec-poly-many-one-red-combinatorial.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Combinatorial Auction Winner Determination Dec](combinatorial-auction-winner-determinati-3.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COMBINATORIAL AUCTION WINNER DETERMINATION belongs to NP](combinatorial-auction-winner-determinati-4.md)
- [SAT reduces to COMBINATORIAL AUCTION WINNER DETERMINATION](sat-dec-poly-many-one-red-combinatorial.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. H. Rothkopf, A. Pekeč and R. M. Harstad, "Computationally manageable combinational auctions", Management Science 44(8) (1998), 1131-1147, doi:10.1287/mnsc.44.8.1131.
- T. Sandholm, "Algorithm for optimal winner determination in combinatorial auctions", Artificial Intelligence 135(1-2) (2002), 1-54, doi:10.1016/S0004-3702(01)00159-X.
