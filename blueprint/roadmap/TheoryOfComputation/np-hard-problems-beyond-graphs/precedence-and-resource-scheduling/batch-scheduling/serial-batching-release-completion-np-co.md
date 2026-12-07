# SERIAL BATCHING WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete

The decision problem SERIAL BATCHING WITH RELEASE DATES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES belongs to NP](serial-batching-release-completion-mem-n.md), and [SAT reduces to SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES](sat-dec-poly-many-one-red-serial-batchin.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SERIAL BATCHING WITH RELEASE DATES, TOTAL COMPLETION TIME as a decision problem](serial-batching-release-completion-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES belongs to NP](serial-batching-release-completion-mem-n.md)
- [SAT reduces to SERIAL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES](sat-dec-poly-many-one-red-serial-batchin.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `s-batch` (serial batching), entry `1|s-batch;r_i|ΣC_i`: minimal NP-hard in the strong sense, citing Lenstra, Rinnooy Kan and Brucker (1977); J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X (`1|r_j|ΣC_j` strongly NP-hard); serial-batching model from P. Baptiste and A. Jouglet, RAIRO Operations Research 35(1) (2001), 107-115, doi:10.1051/ro:2001105.
