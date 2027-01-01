# QSGD: unbiased gradient quantization with bounded variance

The QSGD stochastic quantizer is unbiased with explicitly bounded variance and sparsity, so SGD with quantized gradients keeps its convergence guarantees while it can save bits of communication in high dimension.

**Theorem (QSGD quantization).** For $v \in \mathbb{R}^d$ and an integer $s \ge 1$, the stochastic quantizer is $Q_s(v)_i = \|v\|_2 \operatorname{sign}(v_i) \, \xi_i(v, s)$, where, with $\ell \in \{0, \dots, s - 1\}$ such that $|v_i|/\|v\|_2 \in [\ell/s, (\ell+1)/s]$, the variable $\xi_i(v, s)$ equals $(\ell + 1)/s$ with probability $s |v_i|/\|v\|_2 - \ell$ and $\ell/s$ otherwise, independently over coordinates, and $Q_s(0) = 0$. Over the reals, with $\|v\|_2$ represented exactly,

$$
\mathbb{E}[Q_s(v)] = v, \qquad \mathbb{E}\|Q_s(v) - v\|_2^2 \le \min\Bigl( \frac{d}{s^2}, \frac{\sqrt d}{s} \Bigr) \|v\|_2^2, \qquad \mathbb{E}\|Q_s(v)\|_0 \le s(s + \sqrt d) .
$$

For the bit count, the source follows the convention that a real number is transmitted as a $32$-bit float: the code sends $\|v\|_2$ in $32$ bits and the signs and integer levels $s \xi_i(v, s)$ of the nonzero coordinates, together with the gaps between their positions, by Elias recursive coding. Under this convention, for $s \ge 2$ the expected length is at most

$$
\Bigl( 3 + \bigl( \tfrac32 + o(1) \bigr) \log\frac{2(s^2 + d)}{s(s + \sqrt d)} \Bigr) s(s + \sqrt d) + 32 .
$$

The fixed-precision encoding of $\|v\|_2$ is a separate convention: exact unbiasedness refers to the real-valued quantizer, and rounding the norm to a float adds a bias. If the norm lies in the normal range of the format and is correctly rounded, the relative bias is at most the unit roundoff. Outside that range it can be larger: a positive norm below half the smallest positive float is rounded to $0$, which gives relative bias one. Consequently, for the real-valued quantizer with an exact norm and an objective with stochastic gradients of second moment at most $B$, stochastic gradients quantized with fresh independent rounding at each step have second moment at most $\bigl( 1 + \min(d/s^2, \sqrt d / s) \bigr) B$, so distributed SGD with quantized gradients inherits the guarantees of SGD with that second moment.

## Expansion

Unbiasedness and the variance bound follow coordinatewise from the two-point distribution of $\xi_i$, whose variance is at most $\min\{ 1/(4s^2), |v_i|/(s\|v\|_2) \}$, summed over coordinates using $\|v\|_1 \le \sqrt d \|v\|_2$. The sparsity bound counts coordinates with nonzero rounded value, and the bit count uses the code length $(1 + o(1)) \log k + 1$ of Elias recursive coding for positive integers $k$, applied to the levels and to the gaps between nonzero coordinates. Pages needed: the stochastic rounding lemma, the variance computation, the sparsity bound, Elias coding lengths, and the transfer of the second-moment bound into SGD convergence.

## Depends on

- [Convergence of stochastic gradient descent](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/integral-sgd-average-sub-le.md)

## Proof depends on

- [Convergence of stochastic gradient descent](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/integral-sgd-average-sub-le.md)

## Sources

- D. Alistarh, D. Grubic, J. Li, R. Tomioka and M. Vojnovic, *QSGD: communication-efficient SGD via gradient quantization and encoding*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), 2017; numbering of arXiv:1610.02132v4, Lemma 3.1 and Theorems 3.2 and 3.4. <https://arxiv.org/abs/1610.02132v4>
