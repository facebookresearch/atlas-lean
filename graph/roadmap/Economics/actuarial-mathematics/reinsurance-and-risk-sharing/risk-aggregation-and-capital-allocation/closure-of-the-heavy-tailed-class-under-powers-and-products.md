# Closure of the heavy-tailed class under powers and products

With the class $\mathcal H$ of [this page](weighted-sums-of-heavy-tailed-losses-dominate-a-single-loss.md): if $F, G \in \mathcal H$ and $\beta > 0$, then $F^\beta \in \mathcal H$ and $FG \in \mathcal H$. In particular, if $X \sim F$ and $Y \sim G$ are independent, the law of $\max\{X, Y\}$, whose distribution function is $FG$, belongs to $\mathcal H$.

## Depends on

- [Weighted sums of extremely heavy-tailed losses dominate a single loss](weighted-sums-of-heavy-tailed-losses-dominate-a-single-loss.md): the class $\mathcal H$.

## Proof depends on

The checks are elementary. $F^\beta$ and $FG$ are distribution functions with essential infimum $0$, as they are positive on $(0, \infty)$ and vanish below $0$. Moreover $h_{F^\beta} = \beta h_F$ and $h_{FG} = h_F + h_G$, and a positive multiple and a sum of subadditive functions are subadditive. For independent $X, Y$, $\Pr\{\max\{X, Y\} \le x\} = F(x)G(x)$.

## Sources

- Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of heavy-tailed distributions", *ASTIN Bulletin*, 2026, <https://doi.org/10.1017/asb.2025.10053>, Section 3.1, Proposition 2(ii) and (iii) (proofs in its appendix).
