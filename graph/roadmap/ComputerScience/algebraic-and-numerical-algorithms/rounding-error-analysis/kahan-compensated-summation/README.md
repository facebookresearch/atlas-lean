# Kahan compensated summation

Kahan's algorithm carries a rounding correction from one addition to the next. The error in a running sum just before rounding and the error in the value returned after rounding are different quantities. Goldberg's Theorem 8 concerns the latter.

- [Kahan's compensated summation algorithm](kahan-summation-algorithm.md)
- [Relative errors of the operations in Kahan's compensated summation](relative-errors-in-kahan-summation.md)
- [Forward errors and child errors in Kahan summation](forward-and-child-errors.md)
- [Local forward error identities in Kahan summation](local-forward-errors.md)
- [Exact recurrence for the child errors in Kahan summation](child-error-recurrence.md)
- [Perturbation bound for the sum returned by Kahan summation](returned-sum-perturbation-bound.md)

## Related topics

- [Per-summand error bound for recursive summation](../rounded-summation-error-bound/recursive-per-summand-bound.md): comparison with left-to-right addition without compensation.
- [Sequential rounded summation](../rounded-summation-error-bound/rsum.md) and [Error and magnitude bounds for rounded summation](../rounded-summation-error-bound/rsum-bound.md): the list recursion starts at the other end.
- [Accurate summation and dot product (Sum2 / Dot2 / DotK)](../accurate-summation-and-dot-product.md): algorithms based on error-free transformations.
- [Floating-point rounding](../../floating-point-rounding/README.md)

## Sources

- D. Goldberg, [*What Every Computer Scientist Should Know About Floating-Point Arithmetic*](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_goldberg.html#1076), edited Sun reprint, *Numerical Computation Guide*, Appendix D, Theorem 8 and *Errors In Summation*. Original *ACM Computing Surveys* 23(1) (1991), 5–48, Theorem 8, p. 34, and Appendix, pp. 45–47 (not read; unverified).
- E. Hallman and I. C. F. Ipsen, *Precision-aware deterministic and probabilistic error bounds for floating point summation*, [authors' manuscript, arXiv:2203.15928v1](https://arxiv.org/pdf/2203.15928v1), §4, (4.1)–(4.4) for the two errors. [Ipsen's publication list](https://ipsen.math.ncsu.edu/papers.html) identifies this manuscript with the paper in *Numerische Mathematik* 155 (2023), 83–119 (not read; unverified).

Further references for the perturbation bound:

- D. E. Knuth, *The Art of Computer Programming*, vol. 2, *Seminumerical Algorithms*, Addison-Wesley, 2nd ed. (1981), p. 572 (not read; unverified). Goldberg cites this page in *Errors In Summation*.
- D. E. Knuth, *The Art of Computer Programming*, vol. 2, *Seminumerical Algorithms*, Addison-Wesley, 3rd ed., §4.2.2, exercise 19 (not read; unverified).
- P. Blanchard, N. J. Higham and T. Mary, *A class of fast and accurate summation algorithms*, MIMS EPrint 2019.6, (2.7) (not read; unverified).
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), §4.3 (not read; unverified).
