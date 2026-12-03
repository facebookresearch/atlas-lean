# Efficiency of the best of a Poisson number of techniques

Let $N$ be Poisson with mean $M > 0$, and let $X_1, X_2, \dots$ be independent of $N$ and of each other, each with distribution function $G$ on $[0, \infty)$. Let $X^* = \max_{k\le N}X_k$, with $X^* = 0$ when $N = 0$.

**Theorem.** For every $q \ge 0$, $\Pr(X^* \le q) = e^{-M(1 - G(q))}$.

**Proof.** Conditioning on $N$ and using independence,

$$\Pr(X^* \le q) = \sum_{n=0}^\infty\frac{M^ne^{-M}}{n!}\,G(q)^n = e^{-M}e^{MG(q)} = e^{-M(1-G(q))}.$$

For $n = 0$ the event holds, since $X^* = 0 \le q$. ∎

The source applies this with $G(q) = \int F((q/z)^{1/\alpha})\,dH(z)$, the distribution of the efficiency $z(\varphi)q_{s(\varphi)}^{\alpha}$ delivered by one random technique. With a law of large numbers for the continuum of entrepreneurs, it obtains the fixed-point equation (12) for the cross-sectional distribution $F$ of efficiencies.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 3, equations (11)–(12). Pages 572–573.
