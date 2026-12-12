# Holmström risk-averse moral-hazard principal–agent problem

Holmström's finite-outcome moral-hazard model studies a risk-neutral principal who cannot observe a risk-averse agent's effort and must design an outcome-contingent wage vector balancing risk sharing against incentives, together with its first-order relaxations.

A **finite-outcome Holmström moral-hazard problem** consists of:

- a compact action interval $A = [\underline{a}, \bar{a}] \subset \mathbb{R}$ and a finite ordered outcome space $Y = \{y_1 < \dots < y_n\} \subset \mathbb{R}$ with strictly positive $C^2$ action-dependent probabilities $p_j(a) > 0$ ($\sum_{j=1}^n p_j(a) = 1$) and cumulative distribution functions $F_k(a) = \sum_{j=1}^k p_j(a)$;
- a twice continuously differentiable, strictly increasing, strictly concave agent Bernoulli utility $u : W \to \mathbb{R}$ on an open wage interval $W = (\underline{w}, \infty)$ with $\underline{w} \ge -\infty$ ($u' > 0$, $u'' < 0$), a twice continuously differentiable increasing convex effort disutility $c : A \to \mathbb{R}$ ($c' > 0$, $c'' \ge 0$), and an outside option $\bar{u} \in \mathbb{R}$;
- a wage vector $w = (w_1, \dots, w_n) \in W^n$ maximizing the risk-neutral principal's expected profit $\sum_{j=1}^n (y_j - w_j) p_j(a)$ over pairs $(w, a) \in W^n \times A$ subject to individual rationality (IR) and global incentive compatibility (IC):

    $$
    \sum_{j=1}^n u(w_j) p_j(a) - c(a) \ge \bar{u}, \qquad a \in \arg\max_{\tilde{a} \in A} \left\{ \sum_{j=1}^n u(w_j) p_j(\tilde{a}) - c(\tilde{a}) \right\}.
    $$

The **relaxed (first-order) program** replaces global IC by the first-order equality $\sum_{j=1}^n u(w_j) p_j'(a) = c'(a)$, and the **doubly-relaxed program** replaces global IC by the inequality $\sum_{j=1}^n u(w_j) p_j'(a) \ge c'(a)$. At an interior action $a^* \in (\underline{a}, \bar{a})$, the **first-order approach is valid for the relaxed program** when a pair $(w^*, a^*)$ solves the relaxed program if and only if it solves the unrelaxed problem, and the **first-order approach is valid for the doubly-relaxed program** when $(w^*, a^*)$ solves the doubly-relaxed program if and only if it solves the unrelaxed problem.

## Depends on

- [Expected utility of a lottery](../../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/expected-utility.md)

## Proof depends on

None.

## Sources

- Bengt Holmström, "Moral Hazard and Observability", *The Bell Journal of Economics* 10(1):74–91, 1979, [doi:10.2307/3003320](https://doi.org/10.2307/3003320), Section 2 (pp. 75–77, footnote 9 for discrete outcome distributions).
- William P. Rogerson, "The First-Order Approach to Principal-Agent Problems", *Econometrica* 53(6):1357–1367, 1985, [doi:10.2307/1913212](https://doi.org/10.2307/1913212), Sections 2, 3, and 5 (pp. 1358–1360, 1362–1364).
