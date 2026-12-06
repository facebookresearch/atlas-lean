# Holmström risk-averse moral-hazard principal–agent problem

Holmström's moral-hazard model studies a risk-neutral principal who cannot observe a risk-averse agent's effort and must design an outcome-contingent wage schedule balancing risk sharing against incentives.

A **Holmström moral-hazard problem** consists of:

- a compact action interval $A = [\underline{a}, \bar{a}] \subset \mathbb{R}$ and a measurable outcome space $Y \subseteq \mathbb{R}$ with strictly positive effort-parametrized densities $f(y \mid a) > 0$ on $Y$ (with respect to Lebesgue or counting measure) that are twice continuously differentiable in $a$;
- a twice continuously differentiable, strictly increasing, strictly concave agent Bernoulli utility $u : W \to \mathbb{R}$ on an open wage domain $W \subseteq \mathbb{R}$ ($u' > 0$, $u'' < 0$), a twice continuously differentiable increasing convex effort disutility $c : A \to \mathbb{R}$ ($c' > 0$, $c'' \ge 0$), and an outside option $\bar{u} \in \mathbb{R}$;
- a measurable wage schedule $w : Y \to W$ maximizing the risk-neutral principal's expected profit $\int_Y (y - w(y)) f(y \mid a)\, dy$ over pairs $(w, a)$ subject to individual rationality (IR) and global incentive compatibility (IC):

    $$
    \int_Y u\bigl(w(y)\bigr) f(y \mid a)\, dy - c(a) \ge \bar{u}, \qquad a \in \arg\max_{\tilde{a} \in A} \left\{ \int_Y u\bigl(w(y)\bigr) f(y \mid \tilde{a})\, dy - c(\tilde{a}) \right\}.
    $$

## Depends on

- [Expected utility of a lottery](../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/expected-utility.md)

## Proof depends on

None.

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 2 (pp. 75–77).
- William P. Rogerson, "The First-Order Approach to Principal-Agent Problems", *Econometrica* 53(6):1357–1367, 1985, [doi:10.2307/1913212](https://doi.org/10.2307/1913212), Section 2 (pp. 1358–1360).
