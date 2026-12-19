# Contracting a multiply and an add into a fused multiply-add can change the result

In binary floating-point arithmetic with rounding to nearest, an expression $a \times b + c \times d$ can be compiled as
$\mathrm{fma}(a, b, c \otimes d)$, as $\mathrm{fma}(c, d, a \otimes b)$ or as $(a \otimes b) \oplus (c \otimes d)$, where $\oplus$ and
$\otimes$ are the rounded addition and multiplication and the fused multiply-add $\mathrm{fma}(x, y, z)$ rounds $x \times y + z$ once.
These evaluations round at different points and can give different results. Contracting a multiply and an add into a
fused multiply-add is therefore not sound, bit for bit or modulo NaN equivalence.

## Depends on

- [Round to nearest, ties to even](fl.md)
- [Bit-for-bit and NaN-equivalent floating-point results](bit-for-bit-and-nan-equivalent-floating-point-results.md)

## Sources

- S. Boldo, J.-H. Jourdan, X. Leroy and G. Melquiond, "Verified Compilation of Floating-Point Computations", *Journal of Automated Reasoning* 54(2), 2015, Sec. 1, p. 3 (the three compilations of $a \times b + c \times d$, and "These sequences of operations may give
  different results, since the round-off errors occur at different points"), and Sec. 3.3, item 3, pp. 11–12
  (CompCert C prohibits contracting a multiply and an add into a fused multiply-add). <https://xavierleroy.org/publi/floating-point-compcert.pdf>
- W. Kahan, "Lecture Notes on the Status of IEEE Standard 754 for Binary Floating-Point Arithmetic", work in progress,
  October 1, 1997, section "Multiply-Accumulate, a Mixed Blessing", p. 5 (fused multiply-adds evaluating $a \times b \pm c \times d$
  can make a complex number times its conjugate non-real). <https://people.eecs.berkeley.edu/~wkahan/ieee754status/IEEE754.PDF>
