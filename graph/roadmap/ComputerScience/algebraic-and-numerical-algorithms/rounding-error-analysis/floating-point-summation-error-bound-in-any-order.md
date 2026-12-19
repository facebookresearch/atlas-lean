# Floating-point summation error bound in any order

In IEEE 754 binary floating-point arithmetic with working precision $p$, relative rounding error unit $\mathrm{eps} = 2^{-p}$, underflow unit $\mathrm{eta}$ (the smallest positive subnormal number), rounding to nearest and no overflow, let $a_1, \dots, a_n$ be floating-point numbers with $(n-1)\,\mathrm{eps} < 1$, and let $a$ be their sum computed in
floating-point arithmetic, with the $n - 1$ additions performed in any order. Then

$$
\Bigl\lvert a - \sum_{i=1}^n a_i \Bigr\rvert \le \gamma_{n-1} \sum_{i=1}^n \lvert a_i \rvert, \qquad \gamma_k = \frac{k\,\mathrm{eps}}{1 - k\,\mathrm{eps}},
$$

also in the presence of underflow.

## Depends on

- [The constant $\gamma_n$ of rounding error analysis](gamma.md)

## Sources

- T. Ogita, S. M. Rump and S. Oishi, "Accurate Sum and Dot Product", *SIAM J. Sci. Comput.* 26(6):1955–1988, 2005, Sec. 2, eq. (2.4) and the sentence after it ("this result holds independent of the order of the floating point
  summation and also in the presence of underflow"), p. 6. <https://www.tuhh.de/ti3/paper/rump/OgRuOi05.pdf>
