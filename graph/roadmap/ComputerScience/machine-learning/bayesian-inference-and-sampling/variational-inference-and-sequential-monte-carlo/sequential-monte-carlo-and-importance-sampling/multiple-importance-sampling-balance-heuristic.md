# Veach-Guibas theorem: near-optimality of the balance heuristic

Combining samples from several proposals with the balance heuristic weights is nearly optimal: its variance exceeds that of any other admissible weighting by at most a term of order the squared integral over the smallest sample size.

**Theorem (Veach–Guibas).** Let $f\ge0$ be integrable on a measurable space with $\mu=\int f\in[0,\infty)$, let $p_1,\dots,p_m$ be probability densities such that $\sum_ip_i>0$ wherever $f>0$, and draw independently $n_i\ge1$ samples $X_{i1},\dots,X_{in_i}$ from each $p_i$. Call weights $w_1,\dots,w_m\ge0$ admissible if $\sum_iw_i(x)=1$ whenever $f(x)>0$ and $w_i(x)=0$ whenever $p_i(x)=0$. The estimator

$$
F_w=\sum_{i=1}^m\frac1{n_i}\sum_{j=1}^{n_i}w_i(X_{ij})\frac{f(X_{ij})}{p_i(X_{ij})}
$$

is unbiased for $\mu$ for every admissible $w$, and the balance heuristic $\hat w_i=n_ip_i/\sum_kn_kp_k$ satisfies, for every admissible $w$ with $\mathrm{Var}(F_w)<\infty$,

$$
\mathrm{Var}(F_{\hat w})\le\mathrm{Var}(F_w)+\Bigl(\frac1{\min_in_i}-\frac1{\sum_in_i}\Bigr)\mu^2 .
$$

Nonnegativity of $f$ is essential. On two points with $f=(1,-1)$, one draw from each of $p_1=(0.9,0.1)$ and $p_2=(0.1,0.9)$, the balance heuristic has variance $0.72$, while assigning each point to its better proposal gives $2/9$, although $\mu=0$. For signed $f$ the bound applies separately to $f^+$ and $f^-$ only after splitting the estimator.

## Expansion

Prove unbiasedness from $E[w_i(X)f(X)/p_i(X)]=\int w_if$ and admissibility. Write $\operatorname{Var}(F_w)=\sum_in_i^{-1}\int w_i^2f^2/p_i-\sum_in_i^{-1}(\int w_if)^2$ and minimize the first term pointwise under the constraint $\sum_iw_i=1$ by Lagrange multipliers, obtaining the balance heuristic. Bound the second term between $\mu^2/\sum_in_i$ and $\mu^2/\min_in_i$ to obtain the stated additive gap.

## Depends on

- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Proof depends on

- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Sources

- E. Veach and L. J. Guibas, *Optimally combining sampling techniques for Monte Carlo rendering*, Proceedings of SIGGRAPH 95, Annual Conference Series (1995), 419–428, Theorem 1, <https://doi.org/10.1145/218380.218498>.
