# Pretentious distance between $1$-bounded multiplicative functions

Let $f, g \colon \mathbb{N} \to \mathbb{C}$ and let $X$ be a real number. The Granville–Soundararajan pretentious distance between $f$ and $g$ up to $X$ is

$$
\mathbb{D}(f, g; X) := \left(\sum_{p \le X} \frac{1 - \operatorname{Re}\bigl(f(p)\overline{g(p)}\bigr)}{p}\right)^{1/2},
$$

where the sum runs over primes $p \le X$. It quantifies how closely two $1$-bounded multiplicative functions align on primes and governs Halász's mean-value theorem; each summand is nonnegative when $|f(p)\overline{g(p)}| \le 1$. For $T \ge 1$ and $x \ge 2$, Halász's theorem also uses the minimum parameter $M(f; x, T) := \min_{|t| \le 2T} \mathbb{D}(f, n^{it}; x)^2$ over Archimedean characters $n \mapsto n^{it}$, and one says that $f$ *pretends* to be $g$ if $\lim_{x \to \infty} \mathbb{D}(f, g; x) < \infty$.

## Sources

- A. Granville and K. Soundararajan, *Large character sums: pretentious characters and the Pólya–Vinogradov theorem*, [J. Amer. Math. Soc. 20 (2007), no. 2, 357–384](https://doi.org/10.1090/S0894-0347-06-00536-4), Section 2.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.4.
