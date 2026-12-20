# Holmström's informativeness principle

In the finite-outcome risk-averse moral-hazard problem, a sufficient statistic $y$ renders any additional finite signal $z$ valueless, whereas under the joint doubly-relaxed first-order approach, failure of local sufficiency at an interior optimal effort $a^*$ allows conditioning wages on $z$ to strictly improve principal profit.

Augment a finite-outcome [Holmström moral-hazard problem](risk-averse-principal-agent-moral-hazard-model.md) with a finite contractible signal space $Z$ having strictly positive $C^2$-in-$a$ joint probabilities $p(y, z \mid a) > 0$ whose marginal matches the outcome law ($\sum_{z \in Z} p(y, z \mid a) = p_y(a)$ for every $y \in Y$ and $a \in A$), and let $(w^*(y), a^*)$ be an interior optimal outcome-only contract with $a^* \in (\underline{a}, \bar{a})$ and $c'(a^*) > 0$. Say that $y$ is a **sufficient statistic** for $(y, z)$ with respect to $a$ if there exist nonnegative functions $h : Y \times Z \to \mathbb{R}_+$ and $g : Y \times A \to \mathbb{R}_+$ such that $p(y, z \mid a) = h(y, z) g(y, a)$ for all $(y, z) \in Y \times Z$ and all $a \in A$ (Holmström Equation (17)).

**Theorem (Holmström 1979, Section 5, Proposition 3).**

1. **Global sufficiency implies zero value:** If $y$ is a sufficient statistic for $(y, z)$ with respect to $a \in A$, then any contract $w : Y \times Z \to W$ is weakly dominated by the outcome-only certainty-equivalent contract $\tilde{w}(y)$ (strictly dominated whenever $u$ is strictly concave and $w(y, z)$ varies with $z$ at some $y$).
2. **Failure of local sufficiency implies strict value under the joint first-order approach:** Suppose in addition that the first-order approach is valid for the doubly-relaxed program on the enlarged signal space $Y \times Z$ (so a pair $(w, a) \in W^{Y \times Z} \times A$ solves the unrelaxed $(y, z)$-contingent problem if and only if it solves the doubly-relaxed $(y, z)$-contingent program). If the likelihood ratio $p_a(y, z \mid a^*) / p(y, z \mid a^*)$ is not constant in $z$ at some outcome $y \in Y$, then there exists a $(y, z)$-contingent contract $\tilde{w} : Y \times Z \to W$ together with a participating, globally optimal agent response $\tilde{a} \in A$ achieving strictly higher principal profit than $(w^*(y), a^*)$.

**Proof sketch.** For part 1, letting $q(z \mid y) = h(y, z) / \sum_{z'} h(y, z')$ (independent of $a \in A$ by global sufficiency) and defining $\tilde{w}(y)$ by $u(\tilde{w}(y)) = \sum_{z \in Z} q(z \mid y) u(w(y, z))$ preserves the agent's expected utility for every $a \in A$ (hence IR and global IC) while reducing expected wage $\mathbb{E}[\tilde{w}(y) \mid a] \le \mathbb{E}[w(y, z) \mid a]$ (strictly whenever $w(y, z)$ varies with $z$) by finite Jensen's inequality for strictly concave $u$. For part 2, suppose for contradiction that no participating, globally IC pair $(\tilde{w}, \tilde{a})$ on $Y \times Z$ strictly improves on $(w^*(y), a^*)$. Embedding $w^*(y, z) = w^*(y)$ preserves marginals $\sum_{z \in Z} p(y, z \mid a) = p_y(a)$ and hence IR, global IC at $a^*$, and profit, so $(w^*(y, z), a^*)$ solves the unrelaxed $(y, z)$-contingent problem and therefore, by validity of the doubly-relaxed first-order approach on $Y \times Z$, solves the doubly-relaxed $(y, z)$-contingent program. Fixing $a^*$, $w^*$ minimizes $\sum_{y, z} w(y, z) p(y, z \mid a^*)$ over $w \in W^{Y \times Z}$ subject to IR and first-order IC $\sum_{y, z} u(w(y, z)) p_a(y, z \mid a^*) \ge c'(a^*)$. Because $p_a(y, z \mid a^*) / p(y, z \mid a^*)$ varies in $z$ at some $y$, $p_a(\cdot, \cdot \mid a^*)$ is not proportional to $p(\cdot, \cdot \mid a^*)$ and the two constraint gradients on $W^{Y \times Z}$ are linearly independent; by the [KKT inequality theorem](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md) (just as in the [optimal sharing rule](holmstrom-optimal-sharing-rule.md)), there exist $\tilde{\lambda}, \tilde{\mu} \ge 0$ such that for all $(y, z) \in Y \times Z$,

$$
\frac{1}{u'(w^*(y))} = \tilde{\lambda} + \tilde{\mu} \frac{p_a(y, z \mid a^*)}{p(y, z \mid a^*)}.
$$

Here $\tilde{\mu} > 0$, because $\tilde{\mu} = 0$ would make $w^*(y)$ constant in $y$ (by strict concavity of $u$) and yield $\sum_{y, z} u(w^*(y)) p_a(y, z \mid a^*) = 0 < c'(a^*)$, contradicting first-order IC. Since the left-hand side depends only on $y$ and $\tilde{\mu} > 0$, $p_a(y, z \mid a^*) / p(y, z \mid a^*)$ must be constant in $z$ for every $y$, a contradiction.

## Depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)
- [Holmström optimal risk-sharing rule under moral hazard](holmstrom-optimal-sharing-rule.md)

## Proof depends on

- [Holmström optimal risk-sharing rule under moral hazard](holmstrom-optimal-sharing-rule.md)
- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md)
- [Finite Jensen inequality for concave functions](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 5, Equations (16)–(17) and Proposition 3 (pp. 83–86).
- Pierre Chaigneau, Alex Edmans, and Daniel Gottlieb, "The informativeness principle without the first-order approach", *Games and Economic Behavior* 113:743–755, 2019, [doi:10.1016/j.geb.2018.08.006](https://doi.org/10.1016/j.geb.2018.08.006), Section 2, Equation (8) (pp. 745–746; explicit first-order-approach requirement for local informativeness).
- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.6 (pp. 167–172).
