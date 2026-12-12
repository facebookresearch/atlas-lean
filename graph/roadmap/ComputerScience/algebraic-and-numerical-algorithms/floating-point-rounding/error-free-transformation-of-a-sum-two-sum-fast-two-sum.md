# Error-free transformation of a sum (TwoSum, FastTwoSum)

In binary floating-point arithmetic with round-to-nearest (unbounded exponents, or a bounded format with subnormals), for
floating-point numbers $a$ and $b$ such that no operation below overflows:

1. Knuth's TwoSum, $s = \mathrm{fl}(a + b)$, $b' = \mathrm{fl}(s - a)$, $a' = \mathrm{fl}(s - b')$,
   $e = \mathrm{fl}(\mathrm{fl}(a - a') + \mathrm{fl}(b - b'))$, returns $s = \mathrm{fl}(a + b)$ and a floating-point number $e$ with
   $s + e = a + b$ exactly;
2. Dekker's FastTwoSum, $s = \mathrm{fl}(a + b)$, $e = \mathrm{fl}(b - \mathrm{fl}(s - a))$, satisfies the same identity when
   $\lvert a \rvert \ge \lvert b \rvert$.

Both statements use the round-to-nearest model, not only a relative-error bound.

## Depends on

- [Round to nearest, ties to even](fl.md)
- [Binary floating-point numbers](is-float.md)

## Proof depends on

- [The relative error bound](abs-fl-sub-le.md)
- [Floating-point subtraction is exact under Sterbenz's condition](fl-sub-eq-sub.md)
- [FastTwoSum is error-free under the exponent condition](fast-two-sum-under-the-exponent-condition.md)

## Sources

- Accurate Sum and Dot Product — T. Ogita, S. M. Rump, S. Oishi, SIAM J. Sci. Comput. 26(6):1955-1988, 2005, DOI 10.1137/030601818, Sec. 1 eq. (1.1); Algorithm 1.1 (FastTwoSum, Dekker), Algorithm 3.1 (TwoSum, Knuth) and Theorem 3.4. <https://ogilab.w.waseda.jp/ogita/math/doc/2005_OgRuOi.pdf>
- P. Kornerup, V. Lefèvre, N. Louvet and J.-M. Muller, "On the Computation of Correctly-Rounded Sums", INRIA Research Report RR-7262, April 2010, Sec. 1.2, Theorem 1 and the note after it (the condition $\lvert a \rvert \ge \lvert b \rvert$ fulfils the exponent condition of Fast2Sum), p. 4. <https://www.vinc17.net/research/papers/rr_ccrsums2.pdf>
- Verified Compilation of Floating-Point Computations — S. Boldo, J.-H. Jourdan, X. Leroy, G. Melquiond, Journal of Automated Reasoning, Sec. 1 (Fast-Two-Sum for $\lvert a \rvert \ge \lvert b \rvert$). <https://xavierleroy.org/publi/floating-point-compcert.pdf>
