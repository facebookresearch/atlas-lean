# Unit-circle roots of self-inversive polynomials

For a self-inversive complex polynomial, zeros off the unit circle come in reflected pairs. Comparing the modulus of one coefficient against the sum for all indices outside its pair can determine how many zeros are left on the circle. Vieira gives two strict tests: the stronger one counts those zeros exactly and proves they are simple; the weaker one guarantees a lower bound.

## The symmetry and the open-disk count

- [Self-inversive polynomials](self-inversive.md)
- [The symmetry across the unit circle](reciprocal-pairs.md)
- [Cohn’s disk count for the reflected derivative](cohn.md)

## The exact count and simplicity

- [A dominant term in the reflected derivative](dominant-coefficient.md)
- [The derivative has no zeros on the circle under the strong test](derivative-on-the-circle.md)
- [A strict coefficient test giving the exact number of unit-circle roots](exact-count.md)

## The lower bound

- [The paired terms on the circle form a real cosine](paired-phase.md)
- [A weaker coefficient test giving a lower bound on unit-circle roots](lower-count.md)

## Related results

- [Reversing the coefficients of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/coefficient-reversal.md) concerns ordinary reversal; the symmetry here also conjugates the coefficients.
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md) compares zeros inside the disk, and [Double root criterion](../../taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md) detects a multiple zero at a specified point.
- [The strict coefficient test on a disk](https://github.com/facebookresearch/atlas-lean/blob/1bf6ca6411a927c0658ea026c8f98b8d620b24b5/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/coefficient-test.md) and [A successful Pellet test counts roots with multiplicity](https://github.com/facebookresearch/atlas-lean/blob/1bf6ca6411a927c0658ea026c8f98b8d620b24b5/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/pellet-count.md) give a related strict disk test, not a test for roots on its boundary.

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, (1.2)–(1.5), pp. 1–2; Cohn’s theorem recalled at (1.7), p. 2; (1.8)–(1.19), pp. 2–3, and the argument following (1.21), p. 4.
