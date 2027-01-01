# With two outputs some optimal mechanism offers a single pure bonus below the output gain

In the setting of [an optimal single contract pays only at an extreme likelihood ratio](optimal-single-contract-pays-at-an-extreme-likelihood-ratio.md), suppose there are exactly two outputs, $x_1 < x_2$ (failure and success), and write $\Delta x = x_2 - x_1 > 0$. Then multiplicative separability always holds: with $I(e, \theta) = p^\theta_{e,1}$ and $h(x_1) = -1$, $h(x_2) = 1$, one has

$$
p^\theta_e - p^\theta_{\tilde e} = \left[I(\tilde e, \theta) - I(e, \theta)\right] h
$$

because the two probabilities sum to one.

An optimal mechanism is *essentially unique* if, for almost every type, any other optimal mechanism gives the principal and the agent the same payoffs.

**Theorem.** There exists an essentially unique optimal mechanism that offers a single contract $w^* = (w^*_1, w^*_2)$ to all types, with a zero fixed payment, $w^*_1 = 0$, and a bonus below the incremental output, $w^*_2 < \Delta x$.

Some optimal mechanism pays nothing on failure and, on success, a bonus strictly smaller than the output gain from success; this is the source's Corollary 1, stated there as an existence claim.

*Why.* The source's Theorem 1 (multiplicative separability holds, as shown above) gives an essentially unique optimal mechanism that offers a single contract $w^*$ to all types, type $\theta$ taking an effort $e(\theta)$; the source's Proposition 1 and the comparison below show that this contract has the two properties. For the comparison, take a map $\theta \mapsto e_0(\theta)$ choosing a least-costly effort for each type with $\theta \mapsto p^\theta_{e_0(\theta),i}$ measurable for $i = 1, 2$, which the source's Assumption 1 provides. Here $h_1 / \bar p_1 < 0 < h_2 / \bar p_2$, so $\arg\max_j h_j / \bar p_j = \{2\}$ and $\arg\min_j h_j / \bar p_j = \{1\}$, and by that page either $w^*_1 = 0$ or $w^*_2 = 0$. Compare with the zero contract offered to all types, each type $\theta$ taking the least-costly effort $e_0(\theta)$; this is a mechanism whose profit $\theta \mapsto x_1 + p^\theta_{e_0(\theta),2}\, \Delta x$ is bounded and measurable, hence admissible, and it gives the principal

$$
x_1 + p^\theta_{e_0(\theta),2}\, \Delta x \ge x_1 + \underline p\, \Delta x
$$

from type $\theta$.

- Suppose $w^*_2 = 0 < w^*_1$. Since $e(\theta)$ is optimal under $w^*$ and $c^\theta_{e(\theta)} \ge c^\theta_{e_0(\theta)}$, $p^\theta_{e(\theta),1} w^*_1 \ge p^\theta_{e_0(\theta),1} w^*_1$, so $p^\theta_{e(\theta),2} \le p^\theta_{e_0(\theta),2}$. Then the principal gets

    $$
    x_1 + p^\theta_{e(\theta),2}\, \Delta x - p^\theta_{e(\theta),1} w^*_1 < x_1 + p^\theta_{e_0(\theta),2}\, \Delta x
    $$

    from every type, contradicting optimality. Hence $w^*_1 = 0$.

- With $w^*_1 = 0$, suppose $w^*_2 \ge \Delta x$. The principal gets

    $$
    x_1 + p^\theta_{e(\theta),2}(\Delta x - w^*_2) \le x_1 < x_1 + \underline p\, \Delta x
    $$

    from every type, again contradicting optimality. Hence $w^*_2 < \Delta x$.

## Depends on

- [The screening model](screening-moral-hazard/screening-model.md)
- [Mechanisms with limited liability](screening-moral-hazard/mechanisms-with-limited-liability.md)
- [The agent's payoff](screening-moral-hazard/agent-payoff.md)
- [The principal's payoff](screening-moral-hazard/principal-payoff.md)
- [Mechanisms that offer a single contract](screening-moral-hazard/single-contract-mechanisms.md)
- [Multiplicative separability](screening-moral-hazard/multiplicative-separability.md)
- [An optimal single contract pays only at an extreme likelihood ratio](optimal-single-contract-pays-at-an-extreme-likelihood-ratio.md), for the setting of an optimal single-contract mechanism.

## Proof depends on

The existence of an essentially unique optimal mechanism offering a single contract is the source's Theorem 1, which this roadmap does not state; [a single contract dominates any bounded menu](single-contract-dominates-bounded-menus.md) and [large payments are never optimal](large-payments-are-never-optimal.md) give its reduction to one bounded contract, not the existence. Given such a mechanism, the dichotomy $w^*_1 = 0$ or $w^*_2 = 0$ is the theorem of the extreme likelihood ratio page listed under Depends on, applied with $N = 2$; the rest of the argument uses only the model and its own computations.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Assumption 1, Example 1, Theorem 1, the discussion after Proposition 1, and Corollary 1 (existence of an essentially unique optimal mechanism offering a single contract with zero fixed payment and a bonus below the incremental output). This page states Corollary 1 as the source does, as an existence claim; the source does not state that every optimal contract has these properties, since its essential uniqueness concerns payoffs. Read in the published version (open access, CC BY-NC 4.0).
