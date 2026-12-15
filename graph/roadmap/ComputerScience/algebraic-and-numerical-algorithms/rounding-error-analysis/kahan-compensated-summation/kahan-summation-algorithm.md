# Kahan's compensated summation algorithm

Let $p \ge 1$ be a natural number, let $\mathrm{fl}_p$ be rounding to nearest, ties to even, at precision $p$, and let $x_1, \dots, x_N$, with $N \ge 1$, be binary floating-point numbers with $p$-bit significands. Kahan's compensated summation of $x_1, \dots, x_N$ computes running sums $s_j$, corrected summands $y_j$ and corrections $c_j$. It starts from

$$s_1 = x_1, \qquad c_1 = 0,$$

and for $j = 2, \dots, N$ it sets

$$y_j = \mathrm{fl}_p(x_j - c_{j-1}), \qquad s_j = \mathrm{fl}_p(s_{j-1} + y_j), \qquad c_j = \mathrm{fl}_p\bigl(\mathrm{fl}_p(s_j - s_{j-1}) - y_j\bigr).$$

The computed sum is $s_N$; for $N = 1$ it is $x_1$. In the source's notation, step $j$ computes $Y = y_j$, then $T = s_j$ from $S = s_{j-1}$, then $C = c_j$, and finally sets $S = s_j$.

The page assumes that the summands are binary floating-point numbers with $p$-bit significands and that every operation is rounded by $\mathrm{fl}_p$ with an unbounded exponent range, so that no operation overflows or underflows.

## Remarks

The source prints the algorithm as this program (Goldberg, Theorem 8, p. 34):

```
S = X[1]
C = 0
for j = 2 to N {
  Y = X[j] − C
  T = S + Y
  C = (T − S) − Y
  S = T
}
```

It fixes its rounding in Section 1.5: operations "computed exactly then rounded to the nearest floating-point number" "will be called exactly rounded", and "Throughout the rest of this paper, round to even will be used." (p. 13). Its formats are general: "Floating-point representations have a base $\beta$ (which is always assumed to be even) and a precision $p$." (Section 1.1, p. 6).

The page adds base 2, the unbounded exponent range and that the summands are floating-point numbers; Theorem 8 states none of them.

## Depends on

- [Round to nearest, ties to even](../../floating-point-rounding/fl.md)
- [Binary floating-point numbers](../../floating-point-rounding/is-float.md)

## Sources

- D. Goldberg, *What Every Computer Scientist Should Know About Floating-Point Arithmetic*, ACM Computing Surveys 23(1) (1991), 5–48, Theorem 8 (Kahan Summation Formula), p. 34; Section 1.1, p. 6; Section 1.5, p. 13. Read in the ACM print, <https://www.cs.tufts.edu/comp/40/docs/WhatEveryComputerScientistShouldKnowAboutFloatingPointArithmetic.pdf>, with its published page numbers.
