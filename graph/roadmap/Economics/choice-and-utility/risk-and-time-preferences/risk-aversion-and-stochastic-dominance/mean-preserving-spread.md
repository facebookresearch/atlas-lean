# Mean-preserving spread

A mean-preserving spread moves probability mass from the middle of a distribution toward its tails while keeping the mean fixed; Rothschild and Stiglitz express it through the integrated difference of distribution functions.

**Setting.** Fix real numbers $a < b$. Let $F$ and $G$ be cumulative distribution functions of random variables with values in $[a,b]$, so $F(x) = G(x) = 1$ for $x \ge b$, and put

$$
T(x) = \int_a^x \bigl(G(t) - F(t)\bigr)\,dt, \qquad x \in [a,b].
$$

**Definition (Mean-preserving spread, integral form).** The distribution $G$ *differs from $F$ by mean-preserving spreads*, or is *riskier than* $F$, if $T(x) \ge 0$ for every $x \in [a,b]$ and $T(b) = 0$.

**Remarks.** Since the mean of $F$ equals $b - \int_a^b F(t)\,dt$, the condition $T(b) = 0$ says exactly that $F$ and $G$ have equal means. An elementary spread removes mass $\alpha > 0$ from a point $c$ and places $\alpha h_2/(h_1+h_2)$ at $c - h_1$ and $\alpha h_1/(h_1+h_2)$ at $c + h_2$, where $h_1, h_2 > 0$ and both new points lie in $[a,b]$; it preserves the mean and satisfies the integral condition.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Rothschild, M. and Stiglitz, J. E. (1970). Increasing risk: I. A definition. Journal of Economic Theory 2, 225-243.](https://doi.org/10.1016/0022-0531(70)90038-4)
