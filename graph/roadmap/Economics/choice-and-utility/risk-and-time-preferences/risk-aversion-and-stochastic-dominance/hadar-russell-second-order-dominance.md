# Hadar–Russell second-order stochastic dominance theorem

Every expected-utility maximizer with nondecreasing concave utility prefers one distribution to another exactly when the first dominates the second in the second order.

**Setting.** Fix $a < b$ and distribution functions $F$, $G$ of random variables with values in $[a,b]$.

**Theorem (Hadar and Russell 1969; Hanoch and Levy 1969).** The inequality

$$
\int_{[a,b]} u\,dF \ge \int_{[a,b]} u\,dG
$$

holds for every nondecreasing concave $u \colon [a,b] \to \mathbb{R}$ if and only if $\int_a^x F(t)\,dt \le \int_a^x G(t)\,dt$ for every $x \in [a,b]$.

**Remarks.** Necessity follows from the nondecreasing concave test functions $u(x) = \min(x,c)$, whose expectation under $F$ is $a + \int_a^c (1 - F(t))\,dt$. Sufficiency approximates any nondecreasing concave $u$ by constants plus nonnegative combinations of such test functions. Unlike the Rothschild–Stiglitz order, equal means are not assumed.

## Depends on

- [Second-order stochastic dominance](second-order-stochastic-dominance.md)

## Proof depends on

- [Second-order stochastic dominance](second-order-stochastic-dominance.md)

## Sources

- [Hanoch, G. and Levy, H. (1969). The efficiency analysis of choices involving risk. Review of Economic Studies 36.](https://doi.org/10.2307/2296431)
- Hadar, J. and Russell, W. R. (1969). Rules for ordering uncertain prospects. American Economic Review 59, 25-34.
