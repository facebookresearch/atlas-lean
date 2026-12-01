# CHAMBERLIN-COURANT WINNER DETERMINATION is NP-complete

Determining a Chamberlin–Courant winner with Borda misrepresentation is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP (Borda misrepresentation)](chamberlin-courant-winner-determination-4.md), and [SAT reduces to CHAMBERLIN-COURANT WINNER DETERMINATION (Borda misrepresentation)](sat-dec-poly-many-one-red-chamberlin-cou.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Chamberlin Courant Winner Determination Dec](chamberlin-courant-winner-determination-3.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP (Borda misrepresentation)](chamberlin-courant-winner-determination-4.md)
- [SAT reduces to CHAMBERLIN-COURANT WINNER DETERMINATION (Borda misrepresentation)](sat-dec-poly-many-one-red-chamberlin-cou.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Lu and Boutilier (2011), Theorem 8; Betzler, Slinko, and Uhlmann (2013), Theorem 2.
