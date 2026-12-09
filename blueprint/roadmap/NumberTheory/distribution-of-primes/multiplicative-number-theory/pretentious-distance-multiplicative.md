# Pretentious distance between $1$-bounded multiplicative functions

The Granville–Soundararajan pretentious distance $\mathbb{D}(f, g; x) = \bigl(\sum_{p \le x} \frac{1 - \operatorname{Re}(f(p)\overline{g(p)})}{p}\bigr)^{1/2}$ quantifies how closely two $1$-bounded multiplicative functions align on primes up to $x$ and governs Halász's mean-value theorem.

Let $f, g \colon \mathbb{N} \to \mathbb{C}$ be [multiplicative](../../arithmetic-functions/multiplicative-functions/completely-multiplicative-functions/is-multiplicative.md) and [$1$-bounded](../../arithmetic-functions/multiplicative-functions/multiplicative-functions-in-short-intervals/is-one-bounded.md) functions (so $|f(n)| \le 1$ and $|g(n)| \le 1$ for all $n \ge 1$). For every real $x \ge 2$, define the pretentious distance between $f$ and $g$ up to $x$ by

$$
\mathbb{D}(f, g; x) := \left(\sum_{p \le x} \frac{1 - \operatorname{Re}\bigl(f(p)\overline{g(p)}\bigr)}{p}\right)^{1/2} \ge 0,
$$

where the sum runs over primes $p \le x$ (each summand is nonnegative because $|f(p)\overline{g(p)}| \le 1$). For $T \ge 1$ and $x \ge 2$, define the Halász minimum parameter with respect to Archimedean characters $n \mapsto n^{it}$ by

$$
M(f; x, T) := \min_{|t| \le 2T} \mathbb{D}\bigl(f, n^{it}; x\bigr)^2 = \min_{|t| \le 2T} \sum_{p \le x} \frac{1 - \operatorname{Re}\bigl(f(p) p^{-it}\bigr)}{p}.
$$

One says that $f$ *pretends* to be $g$ if $\lim_{x \to \infty} \mathbb{D}(f, g; x) < \infty$.

## Depends on

- [1-bounded function](../../arithmetic-functions/multiplicative-functions/multiplicative-functions-in-short-intervals/is-one-bounded.md)
- [Multiplicative arithmetic functions](../../arithmetic-functions/multiplicative-functions/completely-multiplicative-functions/is-multiplicative.md)

## Proof depends on

None.

## Sources

- A. Granville and K. Soundararajan, *Large character sums: pretentious characters and the Pólya–Vinogradov theorem*, [J. Amer. Math. Soc. 20 (2007), no. 2, 357–384](https://doi.org/10.1090/S0894-0347-06-00536-4), Section 2.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.4.
