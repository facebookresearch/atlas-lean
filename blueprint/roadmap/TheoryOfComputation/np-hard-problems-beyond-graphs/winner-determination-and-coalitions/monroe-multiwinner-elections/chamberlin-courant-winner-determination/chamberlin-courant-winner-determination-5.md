# CHAMBERLIN-COURANT WINNER DETERMINATION is NP-complete

The decision problem [CHAMBERLIN-COURANT WINNER DETERMINATION](chamberlin-courant-winner-determination-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. An instance gives a set $C$ of candidates, a list of voters, each with a strict ranking of $C$, a committee size $k$ with $0 < k \le |C|$, and a misrepresentation bound $B$; the question is whether some committee $W \subseteq C$ of $k$ candidates has total Borda misrepresentation at most $B$, the sum over the voters of the position ($0$ for the top choice, $|C| - 1$ for the last) of their best-ranked member of $W$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP (Borda misrepresentation)](chamberlin-courant-winner-determination-4.md), and [SAT reduces to CHAMBERLIN-COURANT WINNER DETERMINATION (Borda misrepresentation)](sat-dec-poly-many-one-red-chamberlin-cou.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Chamberlin Courant Winner Determination Dec](chamberlin-courant-winner-determination-3.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP (Borda misrepresentation)](chamberlin-courant-winner-determination-4.md)
- [SAT reduces to CHAMBERLIN-COURANT WINNER DETERMINATION (Borda misrepresentation)](sat-dec-poly-many-one-red-chamberlin-cou.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Lu and C. Boutilier, "Budgeted social choice: From consensus to personalized decision making", Proceedings of the 22nd International Joint Conference on Artificial Intelligence (IJCAI 2011), 280-286, https://www.ijcai.org/Proceedings/11/Papers/057.pdf, Theorem 8 (stated for the Borda score `∑ᵥ maxₐ (m - 1 - posᵥ(a)) ≥ t`, which is the bound `B = n (m - 1) - t` on the misrepresentation below).
- N. Betzler, A. Slinko, and J. Uhlmann, "On the computation of fully proportional representation", Journal of Artificial Intelligence Research 47 (2013), 475-519, doi:10.1613/jair.3896, Theorem 2.
