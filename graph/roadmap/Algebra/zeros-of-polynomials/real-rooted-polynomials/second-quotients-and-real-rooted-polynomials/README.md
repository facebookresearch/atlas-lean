# Second quotients and real-rooted polynomials

For a polynomial in one variable with every coefficient nonzero, three consecutive coefficients give a second quotient. Bounds on their absolute values can force all roots of a real polynomial to be real, without assuming that its coefficients have the same sign. Even and odd degrees use different thresholds. The even threshold is sharp; the odd sufficient bound and the general odd lower examples do not coincide.

## Coefficients and thresholds

- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Normalizing the first two coefficients](normalize.md)
- [Finite thresholds for the second quotients](thresholds.md)

## Counting zeros in disks

- [Dominant terms on the normalized circles](dominant-circles.md)
- [Distinct root moduli in even degree](complex-even.md)
- [Distinct root moduli in odd degree](complex-odd.md)

## Real coefficients

- [Real roots at the even-degree threshold](real-even.md)
- [Real roots at the odd-degree sufficient threshold](real-odd.md)

## What the bounds cannot force

- [A multiple root at the even-degree threshold](even-equality.md)
- [Multiple roots near the odd-degree lower bound](odd-lower-example.md)
- [Nonreal roots near the lower bounds](nonreal-examples.md)

## Related results

- [Real-rooted polynomials](../is-real-rooted.md) defines the property being tested.
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md) compares zero counts when one term dominates the remainder on the boundary. See also [The strict coefficient test on a disk](https://github.com/facebookresearch/atlas-lean/blob/1bf6ca6411a927c0658ea026c8f98b8d620b24b5/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/coefficient-test.md) and [A successful Pellet test counts roots with multiplicity](https://github.com/facebookresearch/atlas-lean/blob/1bf6ca6411a927c0658ea026c8f98b8d620b24b5/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/pellet-count.md) for the Pellet disk test.
- [Radius of convergence from consecutive coefficient ratios](https://github.com/facebookresearch/atlas-lean/blob/ae0e5e2c207ccce3867af825281c7986eba8cf31/graph/roadmap/Analysis/sequences-and-series/power-series/radius-of-convergence-from-consecutive-coefficient-ratios.md) concerns the radius of a power series, not the zeros of a finite polynomial.

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, [*A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*](https://arxiv.org/pdf/2207.08108v1), Math. Inequal. Appl. 26 (2023), 69–82; arXiv:2207.08108v1, §1, (1)–(2), (4)–(5), Theorems 1.1(i)–(ii), 1.3(i)–(ii), 1.5(i)–(iv), pp. 1–5; polynomial portions of §§2–3 and 5, pp. 5–10, 14–15.
