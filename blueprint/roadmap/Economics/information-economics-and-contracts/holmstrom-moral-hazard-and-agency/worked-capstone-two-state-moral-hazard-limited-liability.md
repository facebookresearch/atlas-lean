# Worked capstone: two-state moral-hazard contract under limited liability

In the two-state moral-hazard contract with output $y \in \{0, 10\}$, effort costs $c(L) = 0$ and $c(H) = 1$, success probabilities $p_H = 3/4$ and $p_L = 1/4$, outside option $0$, and limited liability $w_L, w_H \ge 0$, the unique optimal contract is $(w_L, w_H) = (0, 2)$ with expected wage $3/2$ and exact limited-liability agency rent $1/2$.

Instantiate the [two-state limited-liability moral-hazard model](limited-liability-two-action-moral-hazard-model.md) with $y_L = 0$, $y_H = 10$, $p_H = 3/4$, $p_L = 1/4$, $c(L) = 0$, $c(H) = 1$, and outside option $\bar{u} = 0$. Expected outputs are $\mathbb{E}[y \mid H] = \frac{3}{4} \cdot 10 = \frac{15}{2}$ and $\mathbb{E}[y \mid L] = \frac{1}{4} \cdot 10 = \frac{5}{2}$, giving first-best surpluses $S(H) = \frac{13}{2}$ and $S(L) = \frac{5}{2}$.

**Theorem (Worked Capstone — Limited Liability).** Under limited liability ($w_L \ge 0$ and $w_H \ge 0$):

1. Incentive compatibility for $H$ holds if and only if $(3/4 - 1/4)(w_H - w_L) \ge 1$, i.e., $w_H - w_L \ge 2$.
2. The unique limited-liability wage schedule minimizing expected wage while implementing $H$ is $(w_L^*, w_H^*) = (0, 2)$, yielding

    $$
    \mathbb{E}[w^* \mid H] = \frac{3}{4}(2) + \frac{1}{4}(0) = \frac{3}{2} > c(H) = 1,
    $$

    and exact limited-liability agency rent

    $$
    U(w^*, H) = \frac{3}{2} - 1 = \frac{1}{2} > 0.
    $$

3. Under principal-favorable tie-breaking at $(0, 2)$ (where $U(w^*, L) = \frac{1}{4}(2) = \frac{1}{2} = U(w^*, H)$), the principal earns profit $\frac{15}{2} - \frac{3}{2} = 6$, which strictly exceeds the profit $\frac{5}{2}$ from implementing $L$ at $(0, 0)$, so $(0, 2)$ with high effort is globally optimal among limited-liability contracts.

**Proof sketch.** Apply the [general two-state limited-liability formula](limited-liability-ic-spread-and-agency-rent-formula.md) with $c = 1$, $p_H = 3/4$, $p_L = 1/4$: $c / (p_H - p_L) = 1 / (1/2) = 2$, expected wage $(3/4)/(1/2) = 3/2$, agency rent $(1/4)/(1/2) = 1/2$, and $(p_H - p_L)(y_H - y_L) = 5 > 3/2$ confirms $H$ strictly beats $L$.

## Depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)
- [Optimal limited-liability wage spread and agency rent in two-state moral hazard](limited-liability-ic-spread-and-agency-rent-formula.md)

## Proof depends on

- [Optimal limited-liability wage spread and agency rent in two-state moral hazard](limited-liability-ic-spread-and-agency-rent-formula.md)

## Sources

- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.3 (pp. 155–158, limited-liability rent calculation).
