# Holmström optimal risk-sharing rule under moral hazard

At an interior solution of the finite-outcome doubly-relaxed moral-hazard program, the inverse marginal utility of the optimal wage is an affine function of the effort likelihood ratio $p_j'(a^*) / p_j(a^*)$ with strictly positive incentive multiplier.

Consider a finite-outcome [Holmström moral-hazard problem](risk-averse-principal-agent-moral-hazard-model.md) with outcomes $Y = \{y_1 < \dots < y_n\}$, strictly positive $C^2$ probabilities $p_j(a) > 0$, strictly concave $C^2$ agent utility $u : W \to \mathbb{R}$ on an open interval $W$, and an interior optimal pair $(w^*, a^*) \in W^n \times (\underline{a}, \bar{a})$ of the doubly-relaxed program (with inequality first-order IC $\sum_{j=1}^n u(w_j) p_j'(a) \ge c'(a)$) satisfying $c'(a^*) > 0$ and first-order stochastic dominance $F_k'(a^*) \le 0$ for all $k$ with $F_k'(a^*) < 0$ for at least one $k$.

**Theorem (Holmström 1979, Equation (7) and Proposition 1; Rogerson 1985, Lemma 2).** There exist Lagrange multipliers $\lambda > 0$ (on IR) and $\mu > 0$ (on the first-order IC inequality) such that for every $j \in \{1, \dots, n\}$,

$$
\frac{1}{u'(w_j^*)} = \lambda + \mu \frac{p_j'(a^*)}{p_j(a^*)}.
$$

In particular, whenever the first-order approach is valid for the doubly-relaxed program at $a^*$, every optimal pair $(w^*, a^*)$ of the unrelaxed problem satisfies this sharing rule with $\mu > 0$ and exposes the risk-averse agent to outcome risk (unlike first-best full insurance, where $w_j^*$ is constant and $\mu = 0$).

**Proof sketch.** Fix $a^*$ and view $w^*$ as a local minimizer of $f(w) = \sum_{j=1}^n w_j p_j(a^*)$ over $w \in W^n \subseteq \mathbb{R}^n$ subject to the two inequality constraints $g_1(w) = \bar{u} + c(a^*) - \sum_{j=1}^n u(w_j) p_j(a^*) \le 0$ and $g_2(w) = c'(a^*) - \sum_{j=1}^n u(w_j) p_j'(a^*) \le 0$. Their gradients $(-u'(w_j^*) p_j(a^*))_j$ and $(-u'(w_j^*) p_j'(a^*))_j$ are linearly independent: since $u' > 0$ and $p_j > 0$, proportionality $p_j'(a^*) = k p_j(a^*)$ summed over $j$ forces $k = \sum_j p_j'(a^*) = 0$, contradicting $F_k'(a^*) < 0$ for some $k$. By the [KKT inequality theorem](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md), there exist $\lambda, \mu \ge 0$ with $p_j(a^*) - \lambda u'(w_j^*) p_j(a^*) - \mu u'(w_j^*) p_j'(a^*) = 0$, giving $1 / u'(w_j^*) = \lambda + \mu p_j'(a^*) / p_j(a^*)$. Summing against $p_j(a^*)$ gives $\lambda = \sum_j p_j(a^*) / u'(w_j^*) > 0$ because $\sum_j p_j'(a^*) = 0$. Finally, $\mu = 0$ would make $u'(w_j^*) = 1/\lambda$ and hence $w_j^*$ constant in $j$ (by strict concavity of $u$), yielding $\sum_j u(w_j^*) p_j'(a^*) = 0 < c'(a^*)$, contradicting first-order IC; therefore $\mu > 0$.

## Depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)

## Proof depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)
- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md)

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 2, Equation (7) and Proposition 1 (pp. 77–78, footnote 9 for discrete outcomes).
- William P. Rogerson, "The First-Order Approach to Principal-Agent Problems", *Econometrica* 53(6):1357–1367, 1985, [doi:10.2307/1913212](https://doi.org/10.2307/1913212), Section 5, Lemma 2 and footnote 8 (p. 1365).
- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 5, Section 5.1 (pp. 191–203).
