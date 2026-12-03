# Regular economies with entry

A [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md) is *regular* if, for some $\alpha \in (0, 1]$:

- every industry's labor and input share parameters sum to one, $\alpha_i = \alpha$ and $\sum_j\omega_{ij} = 1 - \alpha$, and every column of $\Omega$ has the same sum, $\sum_j\omega_{ji} = 1 - \alpha$;
- $\varepsilon_i = \varepsilon$, $\beta_i = 1/N$ and $f_i = f$ for every $i$.

Consider a *symmetric* state: $M_i = M$, $\mu_i = \mu \ge 1$ and $z_i = 1$ for every $i$.

**Theorem.**

1. The supplier centralities are all equal, and so are the consumer centralities. Explicitly, with $c = \tilde M^{\sigma-1}\mu^{-\sigma}$ and $d = \mu^{1-\sigma}\tilde M^{\sigma-1}$ the common diagonal entries (assumed to satisfy $c(1-\alpha) < 1$ and $d(1-\alpha) < 1$),

    $$\tilde\beta_i = \frac{1}{N\,(1 - c(1-\alpha))}, \qquad \tilde\alpha_i = \frac{d\,\alpha}{1 - d(1-\alpha)}.$$

2. When $\sigma = 1$, $\tilde\alpha_i = 1$ and $\tilde\beta_i = \dfrac{1}{N(1 - (1-\alpha)/\mu)}$. If moreover markups are constant, then

    $$\dfrac{\partial\log C}{\partial\log f_i} = -\dfrac{1}{N\alpha(\varepsilon - 1)}$$

    for every $i$.

So in regular Cobb–Douglas economies the consumer centralities do not depend on the connectedness $1 - \alpha$, while the output effect of fixed-cost shocks grows as $\alpha$ falls.

**Proof.**

1. Since $\Omega \ge 0$ has all row sums equal to $1 - \alpha$, $\Omega\mathbf 1 = (1-\alpha)\mathbf 1$. The equal column sums give $\mathbf 1^{\top}\Omega = (1-\alpha)\mathbf 1^{\top}$. The spectral radius of $\Omega$ is at most its maximal row sum $1 - \alpha$. So $I - c\Omega$ and $I - d\Omega$ are invertible, with convergent Neumann series, when $c(1-\alpha), d(1-\alpha) < 1$.
    - $\mathbf 1^{\top}(I - c\Omega) = (1 - c(1-\alpha))\mathbf 1^{\top}$, so

        $$\tilde\beta^{\top} = \frac1N\mathbf 1^{\top}(I - c\Omega)^{-1} = \frac{1}{N(1 - c(1-\alpha))}\mathbf 1^{\top}.$$

    - The consumer centrality solves $\tilde\alpha = d(\alpha\mathbf 1 + \Omega\tilde\alpha)$. The constant vector $\tilde\alpha = \frac{d\alpha}{1 - d(1-\alpha)}\mathbf 1$ satisfies it, because $\Omega\mathbf 1 = (1-\alpha)\mathbf 1$, and the solution is unique since $I - d\Omega$ is invertible.
2. With $\sigma = 1$, $\tilde M^{\sigma-1} = 1$, so $d = 1$ and $c = 1/\mu$, and part 1 gives the values. For the last claim, [GDP with Cobb–Douglas industries and entry](gdp-with-cobb-douglas-industries-and-entry.md) gives

    $$\partial\log C/\partial\log f_i = -\bigl(\beta^{\top}(I - \Omega)^{-1}\bigr)_i/(\varepsilon - 1).$$

    Here

    $$\beta^{\top}(I - \Omega)^{-1} = \frac1N\mathbf 1^{\top}(I - \Omega)^{-1} = \frac{1}{N\alpha}\mathbf 1^{\top},$$

    by the column-sum identity with $c = 1$. ∎

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

- [GDP with Cobb–Douglas industries and entry](gdp-with-cobb-douglas-industries-and-entry.md)

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 5.5, Definition 5.2 and Proposition 5.10. Locators are to the working-paper version, whose numbering differs from the published article. Page 27.
