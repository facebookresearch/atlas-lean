# Existence of solutions of jump kinetics

This page asks when the jump SDE for the copy numbers of a stochastic reaction network has a solution whose running supremum has finite moments on every bounded time interval. The answer depends on growth conditions on the propensities and on the integrability of the initial state.

**Setting.** A reaction network on $D$ species has $R$ reactions. Reaction $r$ fires at propensity $w_r(x) \ge 0$ in state $x \in \mathbb{Z}_+^D$ (vectors of $D$ nonnegative integers) and changes the state by $-\mathbb{N}_r$. Here $\mathbb{N} \in \mathbb{Z}^{D \times R}$ is the stoichiometric matrix, $\mathbb{N}_r$ is its $r$-th column, and $w(x) = (w_1(x), \dots, w_R(x))^{\mathsf T}$. The copy-number process $X_t$, $t \ge 0$, is the solution of the jump SDE driven by a Poisson random measure with state-dependent thinning,

$$dX_t = -\int_{[0,1]} \mathbb{N}\, \hat w(X_{t-}; z)\, \mathcal M(dt \times dz),$$

which is the pathwise version of the chemical master equation. Here $X_{t-}$ is the value of the process just before any jump at time $t$. Let $W_r(x) = \sum_{s\le r} w_s(x)$, $W_0 = 0$ and $W = W_R$. Then $\mathcal M$ is a counting measure on $[0,\infty) \times [0,1]$ with intensity $W(X_{t-})\,dt \times dz$ (arrival times with marks uniform on $[0,1]$). Also $\hat w(x; z) = (\hat w_1, \dots, \hat w_R)(x;z)$, where $\hat w_r(x;z) = 1$ if $W_{r-1}(x) < zW(x) \le W_r(x)$ and $0$ otherwise, so a mark selects reaction $r$ with probability $w_r(x)/W(x)$. Fix a weight vector $l$ with all entries positive and $\min_i l_i = 1$, and write $\|x\|_l = l^{\mathsf T} x$ and $\|x\|_1 = \sum_i |x_i|$. $\mathbb{E}$ denotes expectation, and a random variable is integrable when its expectation is finite.

**Assumptions.** For $x \in \mathbb{Z}_+^D$, with $A, B, \beta_1 > 0$, $\beta_2 \ge 0$ and $\alpha$ of any sign:

1. *(bounded growth)* $-l^{\mathsf T}\mathbb{N} w(x) \le A + \alpha \|x\|_l$;
2. *(absolutely bounded growth)* $(-l^{\mathsf T}\mathbb{N})^2 w(x)/2 \le B + \beta_1 \|x\|_l + \beta_2\|x\|_l^2$ (square taken entrywise).

**Theorem.** Let $p \ge 1$ be an integer. Under Assumptions 1–2 with $\beta_2 = 0$, if $\|X_0\|_l^p$ is integrable then the solution satisfies $\mathbb{E}\sup_{0 \le t \le T}\|X_t\|_1^p < \infty$ for every $T < \infty$; if $\beta_2 > 0$ the same holds when $\|X_0\|_l^{p+1}$ is integrable.

## Expansion

Polynomial propensities are not globally Lipschitz, so standard SDE theory does not apply. The assumptions replace global Lipschitz bounds by growth conditions in a conserved-mass-like norm $\|x\|_l$.

## Sources

- Stefan Engblom, "On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05 (2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892: Assumption 4.1 and Theorem 4.7.
