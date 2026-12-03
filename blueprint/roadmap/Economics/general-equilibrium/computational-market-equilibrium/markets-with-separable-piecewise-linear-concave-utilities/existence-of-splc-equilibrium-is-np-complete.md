# Existence of an SPLC market equilibrium is NP-complete

Consider the decision problem whose instances are Fisher markets with [additively separable piecewise-linear concave utilities](splc-fisher-and-arrow-debreu-markets.md) and rational parameters, written in binary, and which asks whether the market has equilibrium prices; and the analogous problem for Arrow–Debreu markets.

**Theorem.** Both decision problems are [NP-complete](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md).

The source also proves the hardness for $\epsilon$-approximate equilibria with $\epsilon = O(n^{-5})$; this page does not state that variant.

## Depends on

- [Fisher and Arrow–Debreu markets with separable piecewise-linear concave utilities](splc-fisher-and-arrow-debreu-markets.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Equilibria of SPLC markets can be chosen rational](splc-equilibria-can-be-chosen-rational.md)
- [EXACT COVER BY 3-SETS is NP-complete](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/exact-cover-by-3-sets/exact-cover-by3-sets-np-complete.md)

## Proof sketch

Membership in NP comes from [rational equilibria of polynomial bit size](splc-equilibria-can-be-chosen-rational.md), which can be checked in polynomial time with the flow characterization of equilibrium. Hardness is a reduction from exact cover by 3-sets: well-chosen segments make each agent buy a segment wholly or not at all according to how prices compare, so that equilibria encode exact covers. A proof page needs the source's market gadgets and the correctness of the reduction, which the source proves in Section 5, and a page for the polynomial-time check of a candidate equilibrium through the maximum flow of its network.

## Sources

- V. V. Vazirani and M. Yannakakis, "Market equilibrium under separable, piecewise-linear, concave utilities", *Journal of the ACM* 58(3), Article 10, 2011, <https://doi.org/10.1145/1970392.1970394>: Section 2 (the Fisher model), Sections 3–5 (Lemma 3.1, Theorems 4.1 and 5.1), Section 6 (the Arrow–Debreu model) and Section 8 (Theorem 8.1, Lemmas 8.2 and 8.3).
