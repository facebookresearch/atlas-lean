# Contracting a multiply and an add into a fused multiply-add can change the result

In binary64 arithmetic with rounding to nearest, ties to even, evaluating $a \times b + c$ with two roundings,
$\mathrm{fl}(\mathrm{fl}(a \times b) + c)$, and with one, as the fused multiply-add $\mathrm{fma}(a, b, c) = \mathrm{fl}(a \times b + c)$,
can give different results. For example, take $a = b = 1 + 2^{-52}$ and $c = -(1 + 2^{-51})$. The exact product is
$1 + 2^{-51} + 2^{-104}$, so $\mathrm{fl}(a \times b) = 1 + 2^{-51}$ and $\mathrm{fl}(\mathrm{fl}(a \times b) + c) = +0$, while
$\mathrm{fma}(a, b, c) = 2^{-104}$. All values involved are normal binary64 numbers, so neither overflow nor underflow occurs.

Contracting $a \times b + c$ into $\mathrm{fma}(a, b, c)$ is therefore not sound, bit for bit or modulo NaN equivalence; nor is
contracting $a \times b + c \times d$ into $\mathrm{fma}(a, b, \mathrm{fl}(c \times d))$, which is the case $d = 1$ of it.

## Depends on

- [Round to nearest, ties to even](fl.md)
- [Bit-for-bit and NaN-equivalent floating-point results](bit-for-bit-and-nan-equivalent-floating-point-results.md)

## Sources

- S. Boldo, J.-H. Jourdan, X. Leroy and G. Melquiond, "Verified Compilation of Floating-Point Computations", *Journal of Automated Reasoning* 54(2), 2015, Sec. 1, p. 3 ($a \times b + c \times d$ can be compiled as $\mathrm{fma}(a, b, c \otimes d)$, $\mathrm{fma}(c, d, a \otimes b)$ or
  $(a \otimes b) \oplus (c \otimes d)$, and "These sequences of operations may give different results"), and Sec. 3.3,
  item 3, pp. 11–12 (CompCert C prohibits contracting a multiply and an add into a fused multiply-add). <https://xavierleroy.org/publi/floating-point-compcert.pdf>
- W. Kahan, "Lecture Notes on the Status of IEEE Standard 754 for Binary Floating-Point Arithmetic", work in progress,
  October 1, 1997, section "Multiply-Accumulate, a Mixed Blessing", p. 5 (fused multiply-adds evaluating $a \times b \pm c \times d$
  can make a complex number times its conjugate non-real). <https://people.eecs.berkeley.edu/~wkahan/ieee754status/IEEE754.PDF>
