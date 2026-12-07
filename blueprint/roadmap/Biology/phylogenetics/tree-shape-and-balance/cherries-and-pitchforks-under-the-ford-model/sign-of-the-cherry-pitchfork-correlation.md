# Sign of the cherry-pitchfork correlation

This page is about the correlation between the numbers of pitchforks and cherries in a large random tree grown under Ford's alpha model. It asks whether these two counts are eventually positively or negatively correlated, as a function of the parameter $\alpha$.

**Setting.** Under Ford's alpha model with parameter $\alpha \in [0,1]$ (each new leaf attaches to a pendant edge with weight $1-\alpha$ and to any other edge with weight $\alpha$, total weight $n-\alpha$ for a tree with $n$ leaves), let $C_n$ and $A_n$ be the numbers of cherries (two-leaf fringe subtrees) and pitchforks (three-leaf fringe subtrees) of the tree $T_n$ with $n$ leaves. The correlation is $\operatorname{corr}(A_n,C_n) = \operatorname{Cov}(A_n,C_n)/\sqrt{\operatorname{Var}(A_n)\operatorname{Var}(C_n)}$, where $\operatorname{Var}$ denotes variance and $\operatorname{Cov}$ covariance. Here $n_0(\alpha)$ is a constant that depends only on $\alpha$.

**Corollary (correlation sign).** For each $\alpha \in [0,1/2]$ there is $n_0(\alpha)$ with $\operatorname{corr}(A_n,C_n) < 0$ for all $n > n_0(\alpha)$, and for each $\alpha \in (1/2,1)$ there is $n_0(\alpha)$ with $\operatorname{corr}(A_n,C_n) > 0$ for all $n > n_0(\alpha)$.

## Expansion

The covariance leading coefficient changes sign at $\alpha = 1/2$.

## Sources

- Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for the Ford model", Theoretical Population Biology 149 (2023), 27–38, <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850: Corollary 4.7 (Section 4).
