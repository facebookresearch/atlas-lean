# Sum of oriented integrals over adjacent intervals

Let $E$ be a real normed vector space, $\mu$ a Borel measure on $\mathbb R$, $h:\mathbb R\to E$, $(t_k)_{k\ge0}$ a sequence of real numbers and $n\ge0$ an integer. For each $0\le k<n$ assume $h$ is integrable for $\mu$ on both $(t_k,t_{k+1}]$ and $(t_{k+1},t_k]$, with a reversed half-open interval interpreted as empty. Then

$$
\sum_{k=0}^{n-1}\int_{t_k}^{t_{k+1}}h(s)\,d\mu(s)
=\int_{t_0}^{t_n}h(s)\,d\mu(s).
$$

These are [oriented interval integrals](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md). The points need not be ordered or distinct. For $n=0$ the sum is empty. Completeness of $E$ is not required; in an incomplete target the Bochner integral is zero by convention.

## Sources

- [Mathlib, `intervalIntegral.sum_integral_adjacent_intervals`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1119-L1123), with [interval integrability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L73-L74).
