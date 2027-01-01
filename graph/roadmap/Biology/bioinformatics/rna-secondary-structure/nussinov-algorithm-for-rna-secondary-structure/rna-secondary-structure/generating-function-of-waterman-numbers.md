# Functional equation for the generating function of Waterman's numbers

Fix a natural number $m$ (the minimum hairpin size; $m = 0$ is allowed). Let $S_m(n)$ be [Waterman's number](../../mccaskill-partition-function-for-rna-folding/waterman-number.md), defined by $S_m(0) = 1$ and

$$S_m(n + 1) = S_m(n) + \sum_{k=m}^{n-1} S_m(k)\, S_m(n - 1 - k) \qquad (n \ge 0),$$

where an empty sum is $0$. Let

$$y(x) = \sum_{n \ge m} S_m(n)\, x^n$$

be the generating function of these numbers from the index $m$ on (for $m = 0$, of all of them), a formal power series in $x$ with integer coefficients. Then, as formal power series,

$$x^2\, y(x)^2 - \Big(1 - \sum_{k=1}^{m+1} x^k\Big)\, y(x) + x^m = 0.$$

## Depends on

- [Waterman's recursion](../../mccaskill-partition-function-for-rna-folding/waterman-number.md)

## Proof depends on

None.

## Remarks

Other pages state these related results. When every pair of positions may pair, $S_m(n)$ is the [number of secondary structures](../../mccaskill-partition-function-for-rna-folding/card-structures-eq-waterman-number.md) on $n$ positions with minimum hairpin size $m$, so $y(x)$ counts these structures by length from length $m$ on.

## Sources

- P. R. Stein and M. S. Waterman, On some new sequences generalizing the Catalan and Motzkin numbers, Discrete Math. 26 (1979), 261–272 (authors' copy: <https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-031.pdf>): Section 2, equations (1)–(4), pp. 261–262 (the recurrence, whose terms $S_n(m)$ start with $S_0 = \dots = S_{m-1} = 0$ and $S_m = 1$ and count the secondary structures on $n$ points for $n \ge m$; Table 1, p. 264, lists them for $m \le 6$ and $n \le 20$), and Section 3, equations (7)–(9), pp. 263–264 (the generating function $\sum_n S_n(m) x^n$ and its functional equation $x^2y^2 - y/T(m+1) + x^m = 0$ with $1/T(m+1) = 1 - x - \dots - x^{m+1}$, stated for $m \ge 1$ and also for $m = 0$).
