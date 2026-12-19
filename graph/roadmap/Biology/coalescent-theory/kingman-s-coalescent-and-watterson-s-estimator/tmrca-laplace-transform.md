# Laplace transform of the time to the most recent common ancestor in Kingman's coalescent

In Kingman's coalescent for a sample of $n$ lineages, the [holding times](kingman-times.md) $T_k \sim \mathrm{Exp}\bigl(\binom k2\bigr)$, $2 \le k \le n$, are independent (Tavaré 2004, Sec. 2.3), and the [time to the most recent common ancestor](tmrca.md) is $T_{\mathrm{MRCA},n} = \sum_{k=2}^n T_k$. For every $s \ge 0$,

$$E\bigl[e^{-sT_{\mathrm{MRCA},n}}\bigr] = \prod_{k=2}^n \frac{\binom k2}{\binom k2 + s},$$

the product of the transforms of the independent exponential holding times.

## Sources

- Original result: J. F. C. Kingman, The coalescent, Stochastic Process. Appl. 13 (1982), 235–248. <https://doi.org/10.1016/0304-4149(82)90011-4> The holding times follow Tavaré (2004), Sec. 2.3.
- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188.
