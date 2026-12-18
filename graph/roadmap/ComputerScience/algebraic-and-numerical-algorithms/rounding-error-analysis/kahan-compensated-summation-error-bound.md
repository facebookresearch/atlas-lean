# Kahan compensated summation error bound

In binary floating-point arithmetic with round-to-nearest, precision $p$, unit roundoff $\varepsilon = 2^{-p}$, no overflow and no underflow, run Kahan's
compensated summation on $x_1, \dots, x_N$: $s = x_1$, $c = 0$, and for $j = 2, \dots, N$: $y = \mathrm{fl}(x_j - c)$,
$t = \mathrm{fl}(s + y)$, $c = \mathrm{fl}(\mathrm{fl}(t - s) - y)$, $s = t$. The result has the form $s = \sum_j x_j (1 + \delta_j) + r$, where every
summand is perturbed by a relative error $\lvert \delta_j \rvert \le 2\varepsilon$, independent of $N$, and $r$ is a remainder of second order in $\varepsilon$
(Goldberg, Theorem 8). Recursive summation, by contrast, perturbs early summands by relative errors that grow linearly in $N$.

## Expansion

This page becomes ready once these prerequisites are stated:

- An explicit bound on the remainder $r$, of the form $\lvert r \rvert \le C(N, \varepsilon) \sum_j \lvert x_j \rvert$ with all constants given, together with the hypothesis on $N\varepsilon$ under which it holds (statement prerequisite; not yet stated)
- The matching explicit bound for recursive summation, with relative errors bounded in terms of $(N - j + 1)\varepsilon$ (statement prerequisite; not yet stated). [Error and magnitude bounds for rounded summation](rounded-summation-error-bound/rsum-bound.md) bounds the forward error of [sequential rounded summation](rounded-summation-error-bound/rsum.md), which adds a list from its last entry, and states no relative error per summand.
- A proof of the bound for the computed sum $s_N$, with every term of order $\varepsilon^2$ and higher bounded (proof prerequisite; not yet stated). The [relative errors of the operations](kahan-compensated-summation/relative-errors-in-kahan-summation.md) are the first step of the proof printed in the source's Appendix (pp. 45–47). That proof keeps terms up to order $\varepsilon^2$ and computes the coefficient of $x_1$ in $s_n - c_n$; of the coefficient of $x_1$ in the computed sum $s_n$ it asserts only, without an argument, that it is less than the coefficient of $x_1$ in $s_{n+1}$ (p. 47). Leads: D. E. Knuth, *The Art of Computer Programming*, vol. 2, *Seminumerical Algorithms*, Addison-Wesley, from which the source takes its proof (the source says that the formal proof of Theorem 8 in its Appendix is taken from p. 572 of Knuth [1981], p. 44; its reference is the 2nd edition, 1981), and which P. Blanchard, N. J. Higham and T. Mary, *A class of fast and accurate summation algorithms* (MIMS EPrint 2019.6, eq. (2.7)), cite for the bound as exercise 19 of Section 4.2.2 of the 3rd edition; and N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, Section 4.3. Neither book was read.

## Depends on

- [Round to nearest, ties to even](../floating-point-rounding/fl.md)
- [Kahan's compensated summation algorithm](kahan-compensated-summation/kahan-summation-algorithm.md)
- [Unit Roundoff](rounded-summation-error-bound/unit-roundoff.md)

## Proof depends on

- [The relative error bound](../floating-point-rounding/abs-fl-sub-le.md)
- [Relative errors of the operations in Kahan's compensated summation](kahan-compensated-summation/relative-errors-in-kahan-summation.md)

## Sources

- What Every Computer Scientist Should Know About Floating-Point Arithmetic — D. Goldberg, ACM Computing Surveys 23(1), 1991, Theorem 8 (Kahan Summation Formula) and following paragraph; proof in the Appendix, after Knuth. <https://www.cs.tufts.edu/comp/40/docs/WhatEveryComputerScientistShouldKnowAboutFloatingPointArithmetic.pdf>. Read in that copy of the ACM print, with its published page numbers 5–48: Theorem 8 on p. 34, restated on p. 45 with its proof on pp. 45–47.
