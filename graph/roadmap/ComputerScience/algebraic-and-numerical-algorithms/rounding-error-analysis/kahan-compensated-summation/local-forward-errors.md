# Local forward error identities in Kahan summation

Let $p\ge1$ and $u=2^{-p}$. Run Kahan's compensated summation on $N\ge2$ binary floating-point numbers $x_1,\ldots,x_N$ with $p$-bit significands, every operation rounded by $\mathrm{fl}_p$, to nearest with ties to even and an unbounded exponent range, so that no operation overflows or underflows. Use the forward errors (one dot) and child errors (two dots) for the corrected summand $y$, running sum $s$, difference $z$ and correction $c$. Let $s_k=\sum_{i=1}^k x_i$. Denote the relative errors of these four operations by $\eta_k,\sigma_k,\delta_k,\beta_k$, respectively, each of magnitude at most $u$, with $\eta_2=0$.

For $2\le k\le N$ the forward errors satisfy

$$\dot y_k=\ddot y_k+(x_k+\ddot y_k)\eta_k,\qquad
\dot s_k=\ddot s_k+(s_k+\ddot s_k)\sigma_k,$$

$$\dot z_k=\ddot z_k+(x_k+\ddot z_k)\delta_k,\qquad
\dot c_k=\ddot c_k(1+\beta_k).$$

## Depends on

- [Kahan's compensated summation algorithm](kahan-summation-algorithm.md)
- [Forward errors and child errors in Kahan summation](forward-and-child-errors.md)
- [Binary floating-point numbers](../../floating-point-rounding/is-float.md)
- [Round to nearest, ties to even](../../floating-point-rounding/fl.md)
- [Unit Roundoff](../rounded-summation-error-bound/unit-roundoff.md)

## Proof depends on

None.

## Sources

- E. Hallman and I. C. F. Ipsen, *Precision-aware deterministic and probabilistic error bounds for floating point summation*, [authors' manuscript, arXiv:2203.15928v1](https://arxiv.org/pdf/2203.15928v1), §1.2, (1.1) and §4, Algorithm 4.1 and (4.1)–(4.3) for the hypotheses and notation; §4.1, (4.4a)–(4.4d), p. 15 for the identities. The binary format with $u=2^{-p}$ specializes the source's model (1.1). [Journal edition](https://doi.org/10.1007/s00211-023-01370-y), *Numerische Mathematik* 155 (2023), 83–119 (not read; unverified).
