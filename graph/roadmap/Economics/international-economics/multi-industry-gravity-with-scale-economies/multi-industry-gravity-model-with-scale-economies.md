# Multi-industry gravity model with industry-level economies of scale

There are countries $i, n \in \{1, \dots, N\}$ with labor endowments $\bar L_i > 0$ and industries $k \in \{1, \dots, K\}$, where $N$ and $K$ are positive integers, so both index sets are finite and nonempty. Consumers in $n$ spend a share $\beta_{n,k} > 0$ of income on industry $k$, $\sum_k \beta_{n,k} = 1$. Delivering a unit of industry $k$'s good from $i$ to $n$ costs $\tau_{ni,k} \ge 1$ units, with $\tau_{ii,k} = 1$ and $\tau_{nl,k} \le \tau_{ni,k} \tau_{il,k}$. Each industry has a trade elasticity $\varepsilon_k > 0$ and a scale elasticity $\psi_k \ge 0$; write $\alpha_k = \varepsilon_k \psi_k$, and let $S_{i,k} > 0$ be industry productivity shifters. For wages $w \in (0, \infty)^N$ and an industry-$k$ labor allocation $L_k = (L_{1,k}, \dots, L_{N,k}) \in [0, \infty)^N$, the trade shares, when their denominators are strictly positive, are

$$\lambda_{ni,k}(w, L_k) = \frac{S_{i,k} L_{i,k}^{\alpha_k} (w_i \tau_{ni,k})^{-\varepsilon_k}}{\sum_l S_{l,k} L_{l,k}^{\alpha_k} (w_l \tau_{nl,k})^{-\varepsilon_k}},$$

with a defined share represented by `some` of this value and an undefined share represented by `none` when the denominator is zero. Real powers use $0^0=1$ and $0^a=0$ for $a>0$. Profits per worker in $(i, k)$, for $L_{i,k}>0$, are

$$G_{i,k}(w, L_k) = w_i - \frac{1}{L_{i,k}} \sum_n \lambda_{ni,k}(w, L_k) \, \beta_{n,k} w_n \bar L_n,$$

viewed in the extended real line, with the value of $G_{i,k}$ at $L_{i,k} = 0$ defined by the right-hand limit as the own coordinate $L_{i,k}=t$ tends to zero through $t>0$, holding wages and all other labor coordinates fixed.

- An _equilibrium labor allocation_ of industry $k$ given $w$ is an $L_k$ with $G_{i,k}(w, L_k) \ge 0$, $L_{i,k} \ge 0$ and $L_{i,k} G_{i,k}(w, L_k) = 0$ for every $i$; $\mathcal L_k(w)$ is the set of them. Multiplication is in the extended real line, with $0\cdot(+\infty)=0\cdot(-\infty)=0$.
- Among nonnegative allocations, $L_k$ is _interior_ if $L_{i,k} > 0$ for all $i$, a _corner_ allocation if $L_{i,k} = 0$ for some $i$, and a _complete specialization_ allocation if there is a unique $i^*$ with $L_{i,k} = 0$ for all $i \ne i^*$. This uniqueness condition is literal, without an additional assumption that $L_{i^*,k}>0$.
- $w$ is an _equilibrium wage vector_ if there are $L_k \in \mathcal L_k(w)$, $k = 1, \dots, K$, with $\sum_k L_{i,k} = \bar L_i$ for every $i$.

Trade shares and profits outside the positive-wage, nonnegative-labor domain, and industry-equilibrium sets at nonpositive wage vectors, are unspecified.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- K. Kucheryavyy, G. Lyn and A. Rodríguez-Clare, "Grounded by gravity: a well-behaved trade model with industry-level economies of scale", *American Economic Journal: Macroeconomics* 15(2):372–412, 2023, <https://doi.org/10.1257/mac.20190156>: Section I, the model and the complementary-slackness formulation (11) with profits per worker (10); Section II, trade shares (12) and Table 1 (the mapping to the Armington, Krugman and Melitz–Pareto models); Section III, the two-step equilibrium definition and the definitions of interior, corner and complete specialization allocations. (Read in the published version.)
