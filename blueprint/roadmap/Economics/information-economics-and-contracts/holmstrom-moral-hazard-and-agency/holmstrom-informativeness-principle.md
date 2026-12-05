# Holmström's informativeness principle

In the risk-averse moral-hazard problem, a sufficient statistic $y$ renders any additional signal $z$ valueless, whereas whenever $y$ fails local sufficiency at a unique interior optimal effort $a^*$, conditioning wages on $z$ strictly improves principal profit.

Augment a [Holmström moral-hazard problem](risk-averse-principal-agent-moral-hazard-model.md) with an additional contractible signal $z \in Z$ having joint density $f(y, z \mid a) > 0$ ($C^1$ in $a$), and let $(w^*(y), a^*)$ be an interior optimal outcome-only contract satisfying the [optimal sharing rule](holmstrom-optimal-sharing-rule.md) with $\mu > 0$ and unique interior agent best response $a^*$. Say that $y$ is a **sufficient statistic** for $(y, z)$ with respect to $a$ if $f(y, z \mid a) = h(y, z) g(y \mid a)$ for all $a \in A$ and nonnegative measurable $h, g$ (Holmström Equation (17)).

**Theorem (Holmström 1979, Section 5, Proposition 3).**

1. **Global sufficiency implies zero value:** If $y$ is a sufficient statistic for $(y, z)$ with respect to $a \in A$, then any contract $w(y, z)$ is weakly dominated by the outcome-only certainty-equivalent contract $\tilde{w}(y)$ (strictly dominated whenever $u$ is strictly concave and $w(y, z)$ varies with $z$ on a positive-probability set).
2. **Failure of local sufficiency implies strict value:** Conversely, if the score ratio $f_a(y, z \mid a^*) / f(y, z \mid a^*)$ varies nontrivially with $z$ on a positive-probability set of $(y, z)$, then there exists a contract $w(y, z)$ achieving strictly higher principal profit than the optimal outcome-only contract $w^*(y)$.

**Proof sketch.** For part 1, defining $\tilde{w}(y)$ by $u(\tilde{w}(y)) = \mathbb{E}[u(w(y, z)) \mid y]$ (independent of $a \in A$ by global sufficiency) preserves the agent's expected utility for every $a \in A$ (hence IR and global IC) while strictly reducing expected wage $\mathbb{E}[\tilde{w}(y) \mid a] < \mathbb{E}[w(y, z) \mid a]$ by conditional Jensen's inequality under strict concavity of $u$. For part 2, if $w^*(y)$ remained optimal among $(y, z)$-contingent contracts, Holmström's sharing rule would force $1/u'(w^*(y)) = \lambda + \mu f_a(y, z \mid a^*)/f(y, z \mid a^*)$ a.e., contradicting non-constancy of the right-hand side in $z$ because $\mu > 0$.

## Depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)
- [Holmström optimal risk-sharing rule under moral hazard](holmstrom-optimal-sharing-rule.md)

## Proof depends on

- [Holmström optimal risk-sharing rule under moral hazard](holmstrom-optimal-sharing-rule.md)
- [Concave expected utility prefers the mean of a lottery](../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/concave-utility-prefers-the-mean.md)

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 5, Equations (16)–(17) and Proposition 3 (pp. 84–86).
- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.6 (pp. 167–172).
