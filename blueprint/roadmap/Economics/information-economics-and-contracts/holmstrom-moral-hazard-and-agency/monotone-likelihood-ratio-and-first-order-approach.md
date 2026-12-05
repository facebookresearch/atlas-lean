# Monotone likelihood ratio, CDFC, and validity of the first-order approach

Under the monotone likelihood ratio property (MLRP) and convexity of the distribution function condition (CDFC) in a finite-outcome moral-hazard problem, replacing global incentive compatibility by its first-order condition is valid and yields a nondecreasing optimal wage schedule.

Consider a [Holmström moral-hazard problem](risk-averse-principal-agent-moral-hazard-model.md) with finite ordered outcome space $Y = \{y_1 < \dots < y_n\}$, strictly positive $C^2$ probabilities $p_j(a) > 0$ ($\sum_{j=1}^n p_j(a) = 1$), cumulative probabilities $F_k(a) = \sum_{j=1}^{k} p_j(a)$, and Rogerson's regularity assumptions (including $\lim_{w \downarrow \underline{w}} u(w) = -\infty$ and existence of an interior optimum $a^* \in (\underline{a}, \bar{a})$). Define two distributional conditions:

1. **MLRP:** the score ratio $p_j'(a) / p_j(a)$ is nondecreasing in $j \in \{1, \dots, n\}$ for every $a \in A$.
2. **CDFC:** $F_k(a)$ is convex in $a$ ($F_k''(a) \ge 0$) for every $k \in \{1, \dots, n\}$ and $a \in A$.

**Theorem (Rogerson 1985, Proposition 1 and Corollary 2).** Under MLRP and CDFC, every solution $(w^*, a^*)$ to the relaxed program replacing global IC by the first-order condition

$$
\sum_{j=1}^{n} u\bigl(w(y_j)\bigr) p_j'(a) = c'(a)
$$

features a nondecreasing wage schedule $w^*(y_1) \le \dots \le w^*(y_n)$, makes the agent's objective $a \mapsto \sum_{j=1}^{n} u(w^*(y_j)) p_j(a) - c(a)$ concave in $a$, and is therefore globally incentive compatible and optimal for the original moral-hazard problem.

## Depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)

## Proof depends on

- [Holmström risk-averse moral-hazard principal–agent problem](risk-averse-principal-agent-moral-hazard-model.md)
- [First-order stochastic dominance raises expected utility](../../choice-and-utility/first-order-stochastic-dominance/expected-utility-le-of-first-order-domin-2.md)

## Expansion

Decomposing Rogerson's first-order-approach theorem into self-contained steps requires:

- **Summation by parts for CDFC concavity:** proving that for any nondecreasing sequence $v_j = u(w(y_j))$, the second derivative $\sum_{j=1}^n v_j p_j''(a)$ equals $-\sum_{k=1}^{n-1} F_k''(a)(v_{k+1} - v_k) \le 0$ whenever $F_k'' \ge 0$.
- **Positivity of the IC multiplier $\mu > 0$ under MLRP:** proving that the relaxed program's multiplier on the first-order IC constraint is strictly positive (since first-best flat wages fail IC when $c'(a^*) > 0$), which combined with MLRP forces $1 / u'(w^*(y_j)) = \lambda + \mu p_j'(a^*)/p_j(a^*)$ and hence $w^*(y_j)$ nondecreasing in $j$.
- **Continuous-outcome generalization (Jewitt 1988):** extending validity of the first-order approach to continuous densities under Jewitt's alternative concavity conditions.

## Sources

- William P. Rogerson, "The First-Order Approach to Principal-Agent Problems", *Econometrica* 53(6):1357–1367, 1985, [doi:10.2307/1913212](https://doi.org/10.2307/1913212), Proposition 1 (p. 1364) and Corollary 2 (pp. 1364–1365).
- Ian Jewitt, "Justifying the First-Order Approach to Principal-Agent Problems", *Econometrica* 56(5):1177–1190, 1988, [doi:10.2307/1911363](https://doi.org/10.2307/1911363), Theorem 1 (pp. 1179–1184, continuous-outcome extension).
