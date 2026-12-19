# Exact recurrence for the child errors in Kahan summation

Let $p\ge1$, $u=2^{-p}$, let $x_1,\ldots,x_N$, $N\ge2$, be binary floating-point numbers with $p$-bit significands, and $s_k=\sum_{i=1}^k x_i$. Run Kahan's compensated summation with every operation rounded by $\mathrm{fl}_p$, to nearest with ties to even and an unbounded exponent range, so that no operation overflows or underflows. For the corrected summand, running sum, difference of successive running sums and correction, respectively, write $\ddot y_k,\ddot s_k,\ddot z_k,\ddot c_k$ for the child errors and $\eta_k,\sigma_k,\delta_k,\beta_k$ for the relative rounding errors. The latter have magnitude at most $u$, with $\eta_2=0$.

At the first addition,

$$\ddot y_2=\ddot s_2=0,\qquad \ddot z_2=s_2\sigma_2,\qquad
\ddot c_2=(x_2+\ddot z_2)\delta_2+s_2\sigma_2.$$

For each $3\le k\le N$,

$$\ddot y_k=-\ddot c_{k-1}(1+\beta_{k-1}),$$

$$\ddot s_k=\sum_{j=3}^k\bigl((x_j+\ddot y_j)\eta_j-\ddot c_{j-1}\beta_{j-1}-(x_{j-1}+\ddot z_{j-1})\delta_{j-1}\bigr),$$

$$\ddot z_k=(s_k+\ddot s_k)\sigma_k+(x_k+\ddot y_k)\eta_k+\ddot y_k,\qquad
\ddot c_k=(x_k+\ddot z_k)\delta_k+(s_k+\ddot s_k)\sigma_k.$$

## Depends on

- [Kahan's compensated summation algorithm](kahan-summation-algorithm.md)
- [Forward errors and child errors in Kahan summation](forward-and-child-errors.md)
- [Binary floating-point numbers](../../floating-point-rounding/is-float.md)
- [Round to nearest, ties to even](../../floating-point-rounding/fl.md)
- [Unit Roundoff](../rounded-summation-error-bound/unit-roundoff.md)

## Proof depends on

- [Local forward error identities in Kahan summation](local-forward-errors.md)

## Sources

- E. Hallman and I. C. F. Ipsen, *Precision-aware deterministic and probabilistic error bounds for floating point summation*, [authors' manuscript, arXiv:2203.15928v1](https://arxiv.org/pdf/2203.15928v1), §1.2, (1.1) and §4, Algorithm 4.1 and (4.1)–(4.3) for the setting; §4.1, Theorem 4.1, (4.5) and (4.6a)–(4.6d) and proof, pp. 15–16. The binary format with $u=2^{-p}$ specializes the source's model (1.1). [Journal edition](https://doi.org/10.1007/s00211-023-01370-y), *Numerische Mathematik* 155 (2023), 83–119 (not read; unverified).
