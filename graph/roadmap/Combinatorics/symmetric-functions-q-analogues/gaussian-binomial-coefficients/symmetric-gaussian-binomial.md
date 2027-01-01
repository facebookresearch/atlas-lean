# Symmetric normalization of the Gaussian binomial coefficient

Let $w$ be an indeterminate. For an integer $s\ge0$ let $[s]_w=\dfrac{w^s-w^{-s}}{w-w^{-1}}$, and for integers $M,k\ge0$ let

$$
\binom Mk_{\!w}^{\mathrm{sym}}=\prod_{t=1}^k\frac{[M-t+1]_w}{[t]_w}\quad(k\le M),\qquad\binom Mk_{\!w}^{\mathrm{sym}}=0\quad(k>M).
$$

1. For $k\le M$ it is $w^{-k(M-k)}$ times the [Gaussian binomial coefficient](gauss-binom.md) $\binom Mk_Q$ at $Q=w^2$. So it is a Laurent polynomial in $w$ with nonnegative integer coefficients.
2. It does not change when $w$ is replaced by $w^{-1}$.
3. Its value at $w=1$ is the ordinary binomial coefficient $\binom Mk$.

## Depends on

- [Gaussian binomial coefficient](gauss-binom.md)

## Proof depends on

- [Product formula for Gaussian binomial coefficients](gauss-binom-mul-q-poch-fin-mul-q-poch-fi.md), for item 1

## Expansion

Compare the normalization with the one before Definition 1.6 of the article cited below.

## Sources

- Kyungyong Lee, Li Li, Dylan Rupel and Andrei Zelevinsky, *The existence of greedy bases in rank 2 quantum cluster algebras*, *Advances in Mathematics* **300** (2016), 360–389, DOI `10.1016/j.aim.2016.03.022`; in [arXiv:1405.2414v1](https://arxiv.org/abs/1405.2414v1), Definition 1.6 and (1.5), p. 5: background, for the use of these coefficients.
- The proof is derived here.
