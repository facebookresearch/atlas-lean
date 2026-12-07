# Optimal limited-liability wage spread and agency rent in two-state moral hazard

In the two-action, two-outcome hidden-action agency instance with limited liability $w_L, w_H \ge 0$ and outside option $0$, making high effort a weak best response forces a minimum wage spread $c / (p_H - p_L)$ and leaves the agent a strictly positive exact limited-liability rent $p_L c / (p_H - p_L)$.

Consider the [two-action, two-outcome hidden-action agency instance](limited-liability-two-action-moral-hazard-model.md) with $y_L < y_H$, $0 < p_L < p_H < 1$, and $c > 0$.

**Theorem (Laffont–Martimort Section 4.3).**

1. **Weak best-response spread characterization:** A wage schedule $w = (w_L, w_H) \in \mathbb{R}^2$ makes $H$ a weak best response ($U(w, H) \ge U(w, L)$) if and only if

    $$
    w_H - w_L \ge \frac{c}{p_H - p_L}.
    $$

2. **Unique minimum-payment limited-liability contract for $H$:** The unique wage schedule $(w_L^*, w_H^*)$ that is minimum-payment for $H$ at outside utility $0$ under limited liability, weak best response, and participation is

    $$
    w_L^* = 0, \qquad w_H^* = \frac{c}{p_H - p_L}.
    $$

3. **Minimum expected payment and exact agency rent:** At $(w_L^*, w_H^*)$, expected payment and agency rent are

    $$
    \mathbb{E}[w^* \mid H] = \frac{p_H}{p_H - p_L} c > c, \qquad U(w^*, H) = \mathbb{E}[w^* \mid H] - c = \frac{p_L}{p_H - p_L} c > 0.
    $$

4. **Principal optimality and favorable selection of $H$ over $L$:** The pair $(w^*, H)$ earns strictly higher principal profit than implementing $L$ at $(0, 0)$ if and only if $(p_H - p_L)(y_H - y_L) > \frac{p_H}{p_H - p_L} c$, in which case $H$ is favorably selected under $w^*$ (since $(p_H - p_L)(y_H - y_L) > c$ implies $\Pi(w^*, H) > \Pi(w^*, L)$).

**Proof sketch.** Expanding $w_L + p_H(w_H - w_L) - c \ge w_L + p_L(w_H - w_L)$ gives $(p_H - p_L)(w_H - w_L) \ge c$, proving part 1 since $p_H - p_L > 0$. Writing $\mathbb{E}[w \mid H] = w_L + p_H(w_H - w_L)$ and applying $w_L \ge 0$ and $w_H - w_L \ge c / (p_H - p_L)$ yields the lower bound with unique equality at $w_L^* = 0$, $w_H^* = c / (p_H - p_L)$; at this schedule $U(w^*, H) = p_L c / (p_H - p_L) > 0$, so participation at $0$ holds with strict slack. For part 4, comparing expected profits gives

$$
\Pi(w^*, H) - \Pi\bigl((0, 0), L\bigr) = (p_H - p_L)(y_H - y_L) - \frac{p_H}{p_H - p_L} c,
$$

while $\Pi(w^*, H) - \Pi(w^*, L) = (p_H - p_L)(y_H - y_L) - c > 0$ whenever the former is positive because $p_H / (p_H - p_L) > 1$.

## Depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)

## Proof depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)

## Sources

- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.3 (pp. 155–158).
