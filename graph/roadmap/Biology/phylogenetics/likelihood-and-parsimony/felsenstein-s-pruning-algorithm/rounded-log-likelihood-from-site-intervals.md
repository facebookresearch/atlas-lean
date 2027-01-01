# Rounded log-likelihood enclosure from site intervals

Let $m\ge 0$ be the number of sites. For $1\le s\le m$ let $L_s$ be the site likelihood and
$[q_s^-,q_s^+]$ its rational pruning interval, with $0<q_s^-\le L_s\le q_s^+$.
Fix positive integers $N$ and $p$. Write $\mathrm{fl}_p$ for binary rounding to $p$ significant
bits with unbounded exponent, to nearest with ties to even. All other arithmetic on the
endpoints and error bounds is exact.

For a positive rational $q$ let $k=k(q)$ be the unique integer with $1/2<2^k q\le 1$. Define

$$
P_N(z)=\sum_{j=1}^N\frac{z^j}{j},\qquad
B(q)=-P_N(1-2^k q)-kP_N(1/2),\qquad E(q)=(1+|k|)2^{-N}.
$$

The natural logarithm satisfies $|\log q-B(q)|\le E(q)$. For each site put

$$
a_s=B(q_s^-)-E(q_s^-),\quad b_s=B(q_s^+)+E(q_s^+),\quad c_s=(a_s+b_s)/2,
$$

$$
h_s=\mathrm{fl}_p(c_s),\qquad \delta_s=(b_s-a_s)/2+|h_s-c_s|.
$$

Then $a_s\le\log L_s\le b_s$ and $|h_s-\log L_s|\le\delta_s$. Set $S_{m+1}=0$ and
$S_s=\mathrm{fl}_p(h_s+S_{s+1})$ for $s=m,\ldots,1$. With

$$
D=\bigl((1+2^{-p})^m-1\bigr)\sum_{s=1}^m|h_s|+\sum_{s=1}^m\delta_s,
$$

every rational radius $R\ge D$ gives the enclosure

$$
S_1-R\le\sum_{s=1}^m\log L_s\le S_1+R.
$$

For the empty alignment, $S_1=D=0$.

## Depends on

- [Rational pruning bounds for Jukes–Cantor site likelihoods](rational-jukes-cantor-pruning-bounds.md)
- [Interval enclosure](../../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/encloses.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Round to nearest, ties to even](../../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/fl.md)
- [Sequential rounded summation](../../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/rounded-summation-error-bound/rsum.md)

## Proof depends on

- Mathlib's `Real.abs_log_sub_add_sum_range_le`, `Real.log_mul`, `Real.log_zpow` and `Real.log_le_log`.
- [The midpoint approximates an enclosed value](../../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/abs-sub-mid-le.md)
- [Certified enclosure for a rounded recursive log-likelihood sum](../../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/abs-rsum-sub-sum-le.md)

## Expansion

- Source check: compare the binary rounding convention with Higham (2002), ch. 2.

## Sources

- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM (2002), ch. 2 (floating-point model).
- Mathlib v4.36.0, `Real.abs_log_sub_add_sum_range_le` (logarithm remainder). The enclosure from rational site intervals is derived here.
