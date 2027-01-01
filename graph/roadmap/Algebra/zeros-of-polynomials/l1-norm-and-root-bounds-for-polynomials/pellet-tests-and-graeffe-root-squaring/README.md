# Counting complex polynomial roots with Pellet’s test and Graeffe iteration

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. How many of its roots lie in a given open disk? Translate the center to zero and scale the radius to one. If one coefficient dominates all the others combined, its index gives the count, including multiplicities. Graeffe iteration can separate the roots inside the unit circle from those outside it before the comparison is made.

## The disk and the coefficient comparison

- [The root multiset in a region of the complex plane](roots-in-a-region.md)
- [Two concentric disks isolating a root cluster](isolating-disks.md)
- [The strict coefficient test on a disk](coefficient-test.md)
- [Taylor coefficients as values of Hasse derivatives](taylor-coefficients.md)
- [Coefficients after scaling the polynomial variable](scaled-variable-coefficients.md)
- [Moving the coefficient test to the unit disk](unit-disk-test.md)
- [A successful Pellet test counts roots with multiplicity](pellet-count.md)
- [A separated root cluster passes the unaccelerated test](unaccelerated-separation.md)
- [The inner root factor is close to its leading monomial](inner-root-factor-coefficient-bound.md) — bounds the coefficient mass contributed by the roots in the smaller disk.
- [The outer root factor is close to its constant term](outer-root-factor-coefficient-bound.md) — bounds the nonconstant coefficient mass using reciprocals of the outer roots.
- [Sum of coefficient magnitudes with one index omitted](omitted-coefficient-sum.md) — the comparison sum in the strict Pellet test.
- [The normalized form of the strict coefficient test](normalized-coefficient-test.md) — divides by the distinguished coefficient and splits the comparison at its index.
- [A successful coefficient test remains valid at a smaller factor](coefficient-test-monotone-in-factor.md) — lowering the comparison factor to any value at least one preserves success.
- [A successful Pellet test gives strict domination on the unit circle](pellet-unit-circle-domination.md) — turns coefficient dominance into a pointwise boundary inequality.
- [A dominating monomial determines the root count in the unit disk](dominating-monomial-unit-disk-count.md) — applies Rouché's theorem to the monomial and the polynomial.

## Squaring the roots

- [The Graeffe transform from even and odd coefficients](graeffe-transform.md)
- [The roots and leading coefficient after Graeffe iteration](roots-after-squaring.md)
- [The even coefficient polynomial for Graeffe iteration](graeffe-even-coefficient-polynomial.md) — reindex the coefficients of the even powers.
- [The odd coefficient polynomial for Graeffe iteration](graeffe-odd-coefficient-polynomial.md) — reindex the coefficients of the odd powers.
- [Reconstruction from the even and odd coefficient polynomials](graeffe-parity-reconstruction.md) — recover the input by substituting the square of the indeterminate.
- [Graeffe iteration after substituting the square of the variable](graeffe-product-under-square-substitution.md) — relates one Graeffe step to the product of the input polynomial at opposite arguments.
- [The first Graeffe iterate factors over the squared roots](graeffe-one-step-factorization.md) — gives one linear factor per original root occurrence and squares the leading coefficient.

## Counting after iteration

- [Pellet’s test after shifting and squaring the roots](graeffe-test.md)
- [A successful Graeffe test counts roots in the original disk](graeffe-count.md)
- [Fixed separation factors guarantee success after Graeffe iteration](constant-separation.md)
- [Graeffe iteration reaches the unaccelerated Pellet separation radii](graeffe-pellet-separation-radii.md) — Turns the fixed isolation factors into the degree-dependent radii needed for the coefficient test.
- [Power-of-two normalization preserves the Pellet test](pellet-normalization-invariance.md) — Normalizes the leading coefficient without changing the root multiset or the strict comparison.
- [The Graeffe iteration budget](graeffe-iteration-budget.md) — gives the exact number of root-squaring steps as a function of the degree.
- [An integer cutoff for the Graeffe iteration budget](graeffe-budget-integer-cutoff.md) — determines whether a given number of steps meets the budget using integer powers.
- [Graeffe iteration squares an overall scalar factor](graeffe-iterates-under-scaling.md) — explains why scalar normalization does not affect the final coefficient comparison.

## Related results

- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Root bound by the L1 norm](../aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md)

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), equation (1) and the following normalization remark, p. 4; §2 for disk notation; Definitions 1–2, Theorems 1 and 3, Corollary 1, Lemma 1 and Algorithms 1–2, pp. 12–15.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)
