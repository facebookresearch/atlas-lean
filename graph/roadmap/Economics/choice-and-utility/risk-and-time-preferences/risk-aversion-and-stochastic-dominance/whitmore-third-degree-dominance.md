# Whitmore third-degree stochastic dominance

Whitmore characterized when every increasing, risk-averse and prudent expected-utility maximizer prefers one distribution: its twice-integrated distribution function is lower and its mean is at least as large.

**Setting.** Fix $a < b$ and distribution functions $F$, $G$ on $[a,b]$. Put $F^{(1)} = F$ and $F^{(2)}(x) = \int_a^x F(t)\,dt$, $F^{(3)}(x) = \int_a^x F^{(2)}(t)\,dt$, and similarly for $G$. Let $\mathcal{U}_3$ be the set of three times differentiable $u \colon [a,b] \to \mathbb{R}$ with $u' \ge 0$, $u'' \le 0$ and $u''' \ge 0$.

**Theorem (Whitmore 1970).** The inequality $\int u\,dF \ge \int u\,dG$ holds for every $u \in \mathcal{U}_3$ if and only if

$$
F^{(3)}(x) \le G^{(3)}(x) \text{ for all } x \in [a,b] \quad \text{and} \quad \int_a^b x\,dF(x) \ge \int_a^b x\,dG(x).
$$

**Remarks.** Integration by parts gives $\int u\,d(F - G) = u'(b)(G^{(2)} - F^{(2)})(b) - u''(b)(G^{(3)} - F^{(3)})(b) + \int_a^b u'''(x)(G^{(3)} - F^{(3)})(x)\,dx$, and $(G^{(2)} - F^{(2)})(b)$ is the difference of means; each term is nonnegative under the conditions. Necessity uses the test function $x$ and smooth approximations of $-(c - x)_+^2$, which is not three times differentiable at an interior $c$, followed by a passage to the limit. Second-order dominance implies third-order dominance.

## Depends on

None.

## Proof depends on

- [Hadar–Russell second-order stochastic dominance theorem](hadar-russell-second-order-dominance.md)

## Sources

- Whitmore, G. A. (1970). Third-degree stochastic dominance. American Economic Review 60, 457-459.
- [Ekern, S. (1980). Increasing Nth degree risk. Economics Letters 6, 329-333.](https://doi.org/10.1016/0165-1765(80)90005-1) (general nth-degree version)
