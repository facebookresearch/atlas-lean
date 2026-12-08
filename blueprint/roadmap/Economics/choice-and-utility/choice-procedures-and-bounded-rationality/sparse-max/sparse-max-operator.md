# Sparse max operator

Let actions be $a \in \mathbb R^p$ and parameters $x = (x_1, \dots, x_n) \in \mathbb R^n$, and let $u(a, x)$ be strictly concave in $a$ and twice continuously differentiable near $(a^d, 0)$, where $a^d = \arg\max_a u(a, 0)$ is the *default action*. Derivatives are taken at $(a^d, 0)$, and $u_{aa}$ there is assumed invertible. Let $a_{x_i} = -u_{aa}^{-1} u_{a x_i}$ (how much a change in $x_i$ should move the action), let the agent view $x$ as drawn from a distribution with $\mathbb E[x_i] = 0$ and $\sigma_{ij} = \mathbb E[x_i x_j]$, and let $\Lambda_{ij} = -\sigma_{ij}\, a_{x_i}^\top u_{aa}\, a_{x_j}$ (the cost-of-inattention factors). Fix $\alpha \ge 0$ and $\kappa \ge 0$. The *sparse max* of $u$ (without constraints) is defined by:

1. choose an attention vector

    $$m^* \in \arg\min_{m \in [0, 1]^n}\ \frac12 \sum_{i, j = 1}^n (1 - m_i)\, \Lambda_{ij}\, (1 - m_j) + \kappa \sum_{i=1}^n m_i^\alpha,$$

    and form the sparse representation $x^s_i = m^*_i x_i$;

2. choose the action $a^s = \arg\max_a u(a, x^s)$, with resulting utility $u^s = u(a^s, x)$.

For $\alpha = 0$ the cost term is read as $\kappa$ times the number of nonzero $m_i$: a fixed cost paid for each parameter attended to.

## Depends on

None.

## Proof depends on

None: a definition has no proof.

## Sources

- X. Gabaix, "A sparsity-based model of bounded rationality", *Quarterly Journal of Economics* 129(4) (2014), 1661–1710, <https://doi.org/10.1093/qje/qju024>, Section II (the problem and default action) and Section II.A (equation (5), Definition 1 with (6)–(7)). 1669–1670. The source lets $a$ and $x$ have arbitrary dimensions and writes $a_{x_i} u_{aa} a_{x_j}$; the page writes the quadratic form with a transpose and assumes $u_{aa}$ invertible. The convention for $\alpha = 0$ is the source's: "the case $\alpha = 0$ corresponds to a fixed cost $\kappa$ paid each time $m_i$ is nonzero" (pp. 1669–1670).
