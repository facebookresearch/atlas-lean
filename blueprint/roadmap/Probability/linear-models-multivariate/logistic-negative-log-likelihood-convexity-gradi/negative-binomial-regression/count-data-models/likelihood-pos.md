# Every count matrix is possible with positive exposures

Consider a count-matrix model with
finitely many units and samples for units $g$, samples $j$ and conditions $c$: each sample $j$ is a
replicate of a condition $c(j)$ with exposure (size factor) $s_j \ge 0$, each unit $g$ has a valid
count law $L_g$ (Poisson, or negative binomial with positive shape) and a rate $\lambda_{g,c} > 0$
in each condition, and the count $Y_{gj}$ has law $L_g$ at mean $\mu_{gj} = s_j\lambda_{g,c(j)}$. If
all exposures are positive, every count matrix (the all-zero matrix included) has positive
likelihood (see `CountModel.likelihood`).
