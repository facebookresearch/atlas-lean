# Wolinsky monopolistic competition from search

When consumers search sequentially and at a cost among many firms for idiosyncratic match values, each firm keeps market power over the consumers who visit it, so a symmetric equilibrium price exceeds marginal cost and falls toward cost as search becomes cheap.

**Setting.** A large number of firms (a continuum) with constant marginal cost $c$. Each consumer draws i.i.d. match values $\varepsilon\sim F$ at each firm, with density $f$ positive and log-concave on $[\underline\varepsilon,\bar\varepsilon]$, and gets utility $\varepsilon-p$. Consumers search sequentially at cost $s>0$ per visit, with $0<s<\mathbb{E}\varepsilon-\underline\varepsilon$. The reservation match $\hat x\in(\underline\varepsilon,\bar\varepsilon)$ is the reservation index

$$
\int_{\hat x}^{\bar\varepsilon}(\varepsilon-\hat x)\,dF(\varepsilon)=s .
$$

**Theorem (Wolinsky 1986).** Suppose consumers must buy, or that their outside option is worth at most $\hat x-p^*$, so that they start searching. There is a symmetric equilibrium in which every firm charges

$$
p^*=c+\frac{1-F(\hat x)}{f(\hat x)}>c .
$$

The price $p^*$ is nondecreasing in $s$, and if $f(\bar\varepsilon)>0$ then $p^*\to c$ as $s\to 0$.

## Depends on

- [Pandora sequential search problem](pandora-sequential-search-problem.md)

## Proof depends on

- [Pandora sequential search problem](pandora-sequential-search-problem.md)

## Expansion

- Facing price $p^*$ everywhere, a consumer stops at the first firm with $\varepsilon\ge\hat x$, by the Pandora index rule with identical boxes.
- A firm deviating to $p$ sells to a visitor iff $\varepsilon-p\ge\hat x-p^*$, so its demand is proportional to $1-F(\hat x+p-p^*)$.
- The first-order condition at $p=p^*$ gives the formula; log-concavity makes the deviation profit quasi-concave, so it is a global best response.
- Higher $s$ lowers $\hat x$ and $(1-F)/f$ is nonincreasing under log-concavity, giving monotonicity; as $s\to 0$, $\hat x\to\bar\varepsilon$ and the hazard term vanishes.

## Sources

- Asher Wolinsky, True monopolistic competition as a result of imperfect information, Quarterly Journal of Economics 101(3) (1986), 493-511: [doi:10.2307/1885694](https://doi.org/10.2307/1885694)
