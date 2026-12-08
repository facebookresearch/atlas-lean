# Moment bounds on call and put prices

Let $B_0 > 0$ and let $S_T$ be a nonnegative random variable, with $C(K) = B_0E(S_T - K)^{+}$ and
$P(K) = B_0E(K - S_T)^{+}$. With the convention that $S_T^{-q} = \infty$ on $\{S_T = 0\}$ and that each bound holds
trivially when its right-hand side is infinite:

1. for every $p > 0$ and $K > 0$,

    $$
    \displaystyle C(K) \le B_0\,\frac{E[S_T^{p+1}]}{p + 1}\Bigl(\frac{p}{p + 1}\Bigr)^{p}\frac{1}{K^{p}};
    $$

2. for every $q > 0$ and $K > 0$,

    $$
    \displaystyle P(K) \le B_0\,\frac{E[S_T^{-q}]}{1 + q}\Bigl(\frac{q}{1 + q}\Bigr)^{q}K^{1+q}.
    $$

Consequently $C(K) = O(K^{-p})$ as $K \to \infty$ if $E[S_T^{p+1}] < \infty$, and $P(K) = O(K^{1+q})$ as $K \to 0$ if
$E[S_T^{-q}] < \infty$.

## Depends on

None. Every notion the statement uses is defined on this page.

## Proof depends on

None. The source proof of Theorem 2.1 is the inequality $(s - K)^{+} \le \frac{s^{p+1}}{p+1}(\frac{p}{p+1})^{p}K^{-p}$ for $s > 0$ (tangency at $s = (p+1)K/p$ and convexity) and its analogue for puts, followed by taking expectations; Corollary 2.2 is immediate.

## Sources

- R. W. Lee, "The moment formula for implied volatility at extreme strikes", *Mathematical Finance* 14(3):469–480, 2004, <https://doi.org/10.1111/j.0960-1627.2004.00200.x>, Theorem 2.1 (proof: $(s - K)^{+} \le \frac{s^{p+1}}{p+1}(\frac{p}{p+1})^{p}K^{-p}$ for $s > 0$, by tangency at $s = (p+1)K/p$ and convexity, and similarly for puts) and Corollary 2.2; the text read is the author's accepted manuscript.
