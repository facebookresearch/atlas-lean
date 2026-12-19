# Forward errors and child errors in Kahan summation

Let $p\ge1$, $u=2^{-p}$ and let $x_1,\ldots,x_N$, $N\ge 2$, be binary floating-point numbers with $p$-bit significands. Run Kahan's compensated summation with every operation rounded by $\mathrm{fl}_p$, to nearest with ties to even and an unbounded exponent range, so that no operation overflows or underflows. Write $s_k=\sum_{i=1}^k x_i$ for the exact partial sum. Hats denote computed values: $\widehat s_k$ is the running sum and $\widehat c_k$ the correction, initially $\widehat s_1=x_1$ and $\widehat c_1=0$.

For $2\le k\le N$, write $\widehat y_k$ for the corrected summand and $\widehat z_k$ for the rounded difference $\mathrm{fl}_p(\widehat s_k-\widehat s_{k-1})$. In operation order, $\eta_k,\sigma_k,\delta_k,\beta_k$ are the relative rounding errors for $\widehat y_k,\widehat s_k,\widehat z_k,\widehat c_k$. Each exact result on the computed operands is multiplied by one plus the corresponding error, whose magnitude is at most $u$. Take $\eta_2=0$.

Define the forward errors by

$$\dot s_k=\widehat s_k-s_k,\qquad \dot c_k=\widehat c_k\quad(1\le k\le N),\qquad
\dot y_k=\widehat y_k-x_k,\qquad \dot z_k=\widehat z_k-x_k\quad(2\le k\le N).$$

The child error of an operation is the error in its input expression before the operation rounds. For $2\le k\le N$ these quantities are

$$\ddot y_k=-\dot c_{k-1},\qquad \ddot s_k=\dot s_{k-1}+\dot y_k,\qquad
\ddot z_k=\dot s_k-\dot s_{k-1},\qquad \ddot c_k=\dot z_k-\dot y_k.$$

## Depends on

- [Kahan's compensated summation algorithm](kahan-summation-algorithm.md): the operation order.
- [Binary floating-point numbers](../../floating-point-rounding/is-float.md)
- [Round to nearest, ties to even](../../floating-point-rounding/fl.md)
- [Unit Roundoff](../rounded-summation-error-bound/unit-roundoff.md)
- [Relative errors of the operations in Kahan's compensated summation](relative-errors-in-kahan-summation.md): its $\gamma_k,\delta_k$ correspond to $\delta_k,\beta_k$ here.

## Proof depends on

None.

## Sources

- E. Hallman and I. C. F. Ipsen, *Precision-aware deterministic and probabilistic error bounds for floating point summation*, [authors' manuscript, arXiv:2203.15928v1](https://arxiv.org/pdf/2203.15928v1), §1.2, (1.1) for the arithmetic, §4, Algorithm 4.1 and (4.1) for the operations, §4.1, (4.2) and (4.3) for the errors, pp. 4 and 15. The binary format with $u=2^{-p}$ specializes the source's model (1.1). [Journal edition](https://doi.org/10.1007/s00211-023-01370-y), *Numerische Mathematik* 155 (2023), 83–119 (not read; unverified).
