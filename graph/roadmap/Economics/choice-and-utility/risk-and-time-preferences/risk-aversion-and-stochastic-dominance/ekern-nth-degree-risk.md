# Ekern: increases in nth-degree risk

Ekern defined an increase in nth-degree risk by matching the first n minus one moments and ordering the n-fold integrated distribution functions, and showed that it is disliked exactly by utilities with the matching alternating derivative sign.

**Setting.** Fix $a < b$ and an integer $n \ge 1$. For a distribution function $F$ on $[a,b]$ put $F^{(1)} = F$ and $F^{(k+1)}(x) = \int_a^x F^{(k)}(t)\,dt$. The distribution $G$ has *more nth-degree risk* than $F$ if $G^{(n)}(x) \ge F^{(n)}(x)$ for all $x \in [a,b]$ and $G^{(k)}(b) = F^{(k)}(b)$ for $k = 2, \dots, n$, equivalently $F$ and $G$ have equal moments of orders $1, \dots, n-1$.

**Theorem (Ekern 1980).** The distribution $G$ has more nth-degree risk than $F$ if and only if

$$
\int_{[a,b]} u\,dG \le \int_{[a,b]} u\,dF
$$

for every $n$ times differentiable $u \colon [a,b] \to \mathbb{R}$ with $(-1)^{n+1} u^{(n)} \ge 0$ on $[a,b]$.

**Remarks.** The case $n = 1$ is first-order dominance with $u' \ge 0$, and $n = 2$ is the Rothschild–Stiglitz increase in risk with $u'' \le 0$. The equal-moment conditions are needed because polynomials of degree below $n$ and their negatives belong to the utility class. Repeated integration by parts leaves only $\int_a^b u^{(n)}(x)(F^{(n)} - G^{(n)})(x)\,dx$ up to the sign $(-1)^{n}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Ekern, S. (1980). Increasing Nth degree risk. Economics Letters 6, 329-333.](https://doi.org/10.1016/0165-1765(80)90005-1)
