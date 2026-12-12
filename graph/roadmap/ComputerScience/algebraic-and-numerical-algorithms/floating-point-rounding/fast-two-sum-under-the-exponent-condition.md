# FastTwoSum is error-free under the exponent condition

In binary floating-point arithmetic with round-to-nearest (unbounded exponents, or a bounded format with subnormals), let
$a$ and $b$ be nonzero floating-point numbers with $\lfloor \log_2 \lvert a \rvert \rfloor \ge \lfloor \log_2 \lvert b \rvert \rfloor$,
such that no operation below overflows. Dekker's FastTwoSum, $s = \mathrm{fl}(a + b)$, $e = \mathrm{fl}(b - \mathrm{fl}(s - a))$,
returns $s = \mathrm{fl}(a + b)$ and a floating-point number $e$ with $s + e = a + b$ exactly.

The exponent of a nonzero floating-point number $x$ is $\lfloor \log_2 \lvert x \rvert \rfloor$, or
$\max(\lfloor \log_2 \lvert x \rvert \rfloor, e_{\min})$ in a bounded format with subnormals, so the condition implies the
sources' hypothesis that the exponent of $a$ is at least that of $b$. It holds in particular when $\lvert a \rvert \ge \lvert b \rvert$.

## Depends on

- [Round to nearest, ties to even](fl.md)
- [Binary floating-point numbers](is-float.md)

## Sources

- P. Kornerup, V. Lefèvre, N. Louvet and J.-M. Muller, "On the Computation of Correctly-Rounded Sums", INRIA Research
  Report RR-7262, April 2010, Sec. 1.2, Theorem 1 (Fast2Sum, due to Dekker: radix $\beta \le 3$, subnormal numbers
  available, rounding to nearest, $a$ and $b$ finite and nonzero with the exponent of $a$ at least that of $b$) and the
  note after it ($\lvert a \rvert \ge \lvert b \rvert$ fulfils the condition), p. 4. <https://www.vinc17.net/research/papers/rr_ccrsums2.pdf>
- P. Kornerup, V. Lefèvre and J.-M. Muller, "Computing Integer Powers in Floating-Point Arithmetic", arXiv:0705.4369v1,
  2007, Theorem 1 (Fast2Sum algorithm, citing Theorem C of D. Knuth, *The Art of Computer Programming*, vol. 2, 3rd ed.,
  p. 236: radix at most $3$, rounding to nearest, the exponent of $a$ at least that of $b$), p. 2. <https://arxiv.org/abs/0705.4369v1>
