# Self-dual weighted analytic centers

A self-dual weighted analytic center is an optimal solution of a weighted logarithmic program whose weights equal the optimal multipliers of the constraints they belong to; under boundedness, a positive feasible point and a sign condition on the dual, such a center exists.

## Idea

Ye reduces the Arrow–Debreu exchange market with linear utilities to a fixed point of Fisher markets: for budgets $w$, the Eisenberg–Gale program gives prices $p(w)$, and an Arrow–Debreu equilibrium is a budget vector with $p(w) = w$. Abstracting the program as a weighted analytic center problem, he obtains such a fixed point from Kakutani's theorem, shows that the complementarity conditions follow from the others at a self-dual center, notes that iterating $w \mapsto p(w)$ alone can cycle, and sets up a phase-one problem whose inflation of the supplies cannot be negative. His interior-point algorithms and their complexity bounds are not stated here.

## Statements

- [Existence of a self-dual weighted analytic center](existence-of-a-self-dual-weighted-analytic-center.md)
- [Weighted analytic center and self-dual weighted analytic center](weighted-analytic-center.md)
- [Complementarity is implied at a self-dual center](complementarity-is-implied-at-a-self-dual-center.md)
- [Budget adjustment by equilibrium prices can cycle](budget-adjustment-by-equilibrium-prices-can-cycle.md)
- [The phase-one inflation is nonnegative](the-phase-one-inflation-is-nonnegative.md)

## Background

- [Polynomial-time equilibrium for linear Fisher markets](../polynomial-time-equilibrium-for-linear-fisher-markets/README.md)

## Sources

- Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical Programming*, <https://doi.org/10.1007/s10107-006-0065-5>: Section 2.1 (problem (2) and conditions (3)) and Section 3.1 (problem (16), Theorem 4, Corollary 3 and the example after Corollary 2) and Section 3.2 (the phase-one problem (20) and Lemma 1). The text read is the author's revised manuscript, hosted at <https://web.stanford.edu/class/msande311/arrow-debreu7.pdf>. Locators are to the author's revised manuscript dated February 20, 2004 (revised July 15, 2005), by its page numbers; the published pagination was not checked. Pages 4–5 and 15–20.
