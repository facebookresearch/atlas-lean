# Duality-gap convergence of stochastic dual coordinate ascent

Stochastic dual coordinate ascent reaches expected duality gap epsilon for regularized loss minimization in about (n + 1/(lambda gamma)) log(1/epsilon) steps for smooth losses and about n + L^2/(lambda epsilon) for Lipschitz losses.

**Theorem (stochastic dual coordinate ascent).** For $x_1, \dots, x_n \in \mathbb{R}^d$ with $\|x_i\| \le 1$, convex losses $\phi_i : \mathbb{R} \to \mathbb{R}$ normalized so that $\phi_i(a) \ge 0$ for all $a$ and $\phi_i(0) \le 1$, and $\lambda > 0$, consider the primal and dual problems

$$
P(w) = \frac1n \sum_{i=1}^n \phi_i(w^\top x_i) + \frac{\lambda}{2} \|w\|^2, \qquad D(\alpha) = \frac1n \sum_{i=1}^n -\phi_i^*(-\alpha_i) - \frac{\lambda}{2} \Bigl\| \frac{1}{\lambda n} \sum_{i=1}^n \alpha_i x_i \Bigr\|^2,
$$

with $w(\alpha) = \frac{1}{\lambda n} \sum_i \alpha_i x_i$. The normalization makes the starting point feasible: $D(0) = \frac1n \sum_i \inf_z \phi_i(z) \in [0, 1]$, whether or not the infima are attained (for the logistic loss the infimum $0$ is not attained). SDCA starts from $\alpha^{(0)} = 0$ and at each step maximizes $D$ exactly over one coordinate $\alpha_i$ drawn uniformly and independently of the past. Let $\varepsilon_P > 0$.

1. If every $\phi_i$ is $(1/\gamma)$-smooth, then $\mathbb{E}[P(w^{(T)}) - D(\alpha^{(T)})] \le \varepsilon_P$ whenever

$$
T \ge \Bigl( n + \frac{1}{\lambda \gamma} \Bigr) \log\Bigl( \Bigl( n + \frac{1}{\lambda \gamma} \Bigr) \frac{1}{\varepsilon_P} \Bigr) .
$$

2. If every $\phi_i$ is $L$-Lipschitz with $L > 0$, then the averaged (or randomly selected) output $\bar w$ over iterations $T_0 + 1, \dots, T$ has $\mathbb{E}[P(\bar w) - D(\bar\alpha)] \le \varepsilon_P$ whenever $T_0 \ge \max\{0, \lceil n \log(0.5 \lambda n L^{-2}) \rceil\} + n + 20 L^2 / (\lambda \varepsilon_P)$ and $T \ge T_0 + n + 4 L^2 / (\lambda \varepsilon_P)$.

Without the normalization the start can be infeasible: for $\phi(z) = -z$ one has $\phi^*(0) = +\infty$ and $D(0) = -\infty$.

## Expansion

The core inequality lower-bounds the expected dual increase of one coordinate step by a fraction $s/n$ of the current duality gap minus a term that vanishes for smooth losses when $s = \lambda \gamma n / (1 + \lambda \gamma n)$; iterating gives linear convergence of the dual suboptimality from the initial gap $D(\alpha^*) - D(0) \le 1$, which is where the normalization enters, and the same inequality converts it to a bound on the duality gap. Pages needed: Fenchel duality for regularized loss minimization, the primal–dual link $w(\alpha)$, the one-step dual improvement lemma for smooth and for Lipschitz losses, and the conversion from dual suboptimality to duality gap.

## Depends on

- [Uniform stability of RLM with a strongly convex regularizer](../strongly-convex-rlm-uniform-stability.md)

## Proof depends on

- [Uniform stability of RLM with a strongly convex regularizer](../strongly-convex-rlm-uniform-stability.md)

## Sources

- S. Shalev-Shwartz and T. Zhang, *Stochastic dual coordinate ascent methods for regularized loss minimization*, Journal of Machine Learning Research 14, 567-599, 2013, Theorems 1 and 2, with the standing assumptions of Section 2, with numbering as in arXiv:1209.1873v2. [jmlr.org](https://jmlr.org/papers/v14/shalev-shwartz13a.html)
