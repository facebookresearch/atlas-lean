# Holmström's informativeness principle

In the finite-outcome risk-averse moral-hazard problem, a sufficient statistic $y$ renders any additional finite signal $z$ valueless, whereas whenever $y$ fails local sufficiency at a unique interior optimal effort $a^*$, conditioning wages on $z$ strictly improves principal profit.

Augment a finite-outcome [Holmström moral-hazard problem](risk-averse-principal-agent-moral-hazard-model.md) with a finite contractible signal space $Z$ having strictly positive $C^2$-in-$a$ joint probabilities $p(y, z \mid a) > 0$ whose marginal matches the outcome law ($\sum_{z \in Z} p(y, z \mid a) = p_y(a)$ for every $y \in Y$ and $a \in A$), and let $(w^*(y), a^*)$ be an interior optimal outcome-only contract satisfying the [optimal sharing rule](holmstrom-optimal-sharing-rule.md) with $\mu > 0$ and unique interior agent best response $a^*$. Say that $y$ is a **sufficient statistic** for $(y, z)$ with respect to $a$ if there exist nonnegative functions $h : Y \times Z \to \mathbb{R}_+$ and $g : Y \times A \to \mathbb{R}_+$ such that $p(y, z \mid a) = h(y, z) g(y, a)$ for all $(y, z) \in Y \times Z$ and all $a \in A$ (Holmström Equation (17)).

**Theorem (Holmström 1979, Section 5, Proposition 3).**

1. **Global sufficiency implies zero value:** If $y$ is a sufficient statistic for $(y, z)$ with respect to $a \in A$, then any contract $w : Y \times Z \to W$ is weakly dominated by the outcome-only certainty-equivalent contract $\tilde{w}(y)$ (strictly dominated whenever $u$ is strictly concave and $w(y, z)$ varies with $z$ at some $y$).
2. **Failure of local sufficiency implies strict value:** Conversely, if the likelihood ratio $p_a(y, z \mid a^*) / p(y, z \mid a^*)$ is not constant in $z$ at some outcome $y \in Y$, then there exists a contract $w : Y \times Z \to W$ achieving strictly higher principal profit than the optimal outcome-only contract $w^*(y)$.

**Proof sketch.** For part 1, letting $q(z \mid y) = h(y, z) / \sum_{z'} h(y, z')$ (independent of $a \in A$ by global sufficiency) and defining $\tilde{w}(y)$ by $u(\tilde{w}(y)) = \sum_{z \in Z} q(z \mid y) u(w(y, z))$ preserves the agent's expected utility for every $a \in A$ (hence IR and global IC) while reducing expected wage $\mathbb{E}[\tilde{w}(y) \mid a] \le \mathbb{E}[w(y, z) \mid a]$ (strictly whenever $w(y, z)$ varies with $z$) by finite Jensen's inequality for strictly concave $u$. For part 2, if $w^*(y)$ remained optimal among $(y, z)$-contingent contracts, applying Holmström's sharing rule on $Y \times Z$ would force $1 / u'(w^*(y)) = \lambda + \mu p_a(y, z \mid a^*) / p(y, z \mid a^*)$ for all $(y, z)$, contradicting non-constancy of the right-hand side in $z$ because $\mu > 0$.

## Depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)
- [Holmström optimal risk-sharing rule under moral hazard](holmstrom-optimal-sharing-rule.md)

## Proof depends on

- [Holmström optimal risk-sharing rule under moral hazard](holmstrom-optimal-sharing-rule.md)
- [Finite Jensen inequality for concave functions](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 5, Equations (16)–(17) and Proposition 3 (pp. 84–86).
- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.6 (pp. 167–172).
