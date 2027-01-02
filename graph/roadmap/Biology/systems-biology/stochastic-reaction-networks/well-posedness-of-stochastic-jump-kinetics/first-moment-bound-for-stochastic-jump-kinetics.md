# First-moment bound for stochastic jump kinetics

This page asks how fast the weighted mean copy number of a stochastic reaction network can grow in time. It uses only a one-sided linear growth condition on the propensities along a weight vector.

**Setting.** A reaction network on $D$ species has $R$ reactions. Reaction $r$ fires at propensity $w_r(x) \ge 0$ in state $x \in \mathbb{Z}_+^D$ (vectors of $D$ nonnegative integers) and changes the state by $-\mathbb{N}_r$. Here $\mathbb{N} \in \mathbb{Z}^{D \times R}$ is the stoichiometric matrix, $\mathbb{N}_r$ is its $r$-th column, and $w(x) = (w_1(x), \dots, w_R(x))^{\mathsf T}$. The copy-number process $X_t$, $t \ge 0$, is the solution of the jump SDE driven by a Poisson random measure with state-dependent thinning,

$$dX_t = -\int_{[0,1]} \mathbb{N}\, \hat w(X_{t-}; z)\, \mathcal M(dt \times dz),$$

which is the pathwise version of the chemical master equation. Here $X_{t-}$ is the value of the process just before any jump at time $t$. Let $W_r(x) = \sum_{s\le r} w_s(x)$, $W_0 = 0$ and $W = W_R$. Then $\mathcal M$ is a counting measure on $[0,\infty) \times [0,1]$ with intensity $W(X_{t-})\,dt \times dz$ (arrival times with marks uniform on $[0,1]$). Also $\hat w(x; z) = (\hat w_1, \dots, \hat w_R)(x;z)$, where $\hat w_r(x;z) = 1$ if $W_{r-1}(x) < zW(x) \le W_r(x)$ and $0$ otherwise, so a mark selects reaction $r$ with probability $w_r(x)/W(x)$. Fix a weight vector $l$ with all entries positive and $\min_i l_i = 1$, and write $\|x\|_l = l^{\mathsf T} x$. $\mathbb{E}$ denotes expectation, and $a \vee b$ is the maximum of $a$ and $b$.

**Assumption.** For $x \in \mathbb{Z}_+^D$, with $A > 0$ and $\alpha$ of any sign:

1. *(bounded growth)* $-l^{\mathsf T}\mathbb{N} w(x) \le A + \alpha \|x\|_l$.

**Proposition.** Under Assumption 1 alone, $\mathbb{E}\|X_t\|_l \le \|X_0\|_l e^{\alpha_+ t} + A(e^{\alpha_+ t} - 1)/\alpha_+$ with $\alpha_+ = \alpha \vee 0$, the last term read as its limit $At$ when $\alpha_+ = 0$.

## Expansion

Moment bounds come from Dynkin's formula applied to $\|x\|_l^p$, here with $p = 1$.

## Sources

- Stefan Engblom, "On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05 (2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892: Assumption 4.1 and Proposition 4.2.
