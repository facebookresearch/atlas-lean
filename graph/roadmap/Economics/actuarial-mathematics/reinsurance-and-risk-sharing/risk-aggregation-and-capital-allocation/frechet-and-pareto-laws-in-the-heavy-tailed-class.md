# Fréchet and Pareto laws in the heavy-tailed class

With the class $\mathcal H$ and its strict version $\mathcal H_s$ of [this page](weighted-sums-of-heavy-tailed-losses-dominate-a-single-loss.md) (distribution functions $F$ with essential infimum $0$ for which $h_F(x) = -\log F(1/x)$ is subadditive, respectively strictly subadditive, on $(0, \infty)$):

1. For $0 < \alpha \le 1$, the Fréchet distribution function $F(x) = e^{-x^{-\alpha}}$ ($x > 0$) belongs to $\mathcal H$, and to $\mathcal H_s$ when $\alpha < 1$.
2. The Pareto distribution function $F(x) = 1 - 1/(1 + x)$ ($x > 0$) belongs to $\mathcal H_s$.

## Depends on

- [Weighted sums of extremely heavy-tailed losses dominate a single loss](weighted-sums-of-heavy-tailed-losses-dominate-a-single-loss.md): the classes $\mathcal H$ and $\mathcal H_s$.

## Proof depends on

The two checks are elementary. Fréchet: $h_F(x) = x^\alpha$. For $x, y > 0$ put $t = x/(x + y) \in (0, 1)$; then $(h_F(x) + h_F(y))/h_F(x + y) = t^\alpha + (1 - t)^\alpha$ $\ge t + (1 - t) = 1$, since $s^\alpha = s \cdot s^{\alpha - 1} \ge s$ for $s \in (0, 1)$, with strict inequality when $\alpha < 1$. Pareto: $F(1/x) = 1/(1 + x)$, so $h_F(x) = \log(1 + x)$, and $h_F(x) + h_F(y) = \log(1 + x + y + xy) > \log(1 + x + y) = h_F(x + y)$ for $x, y > 0$, as $\log$ is strictly increasing. Both laws have essential infimum $0$.

## Sources

- Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of heavy-tailed distributions", *ASTIN Bulletin*, 2026, <https://doi.org/10.1017/asb.2025.10053>, Section 3.1, Examples 1 and 2 (the Pareto case there via concavity of $h_F$).
