# Optimal limited-liability wage spread and agency rent in two-state moral hazard

In the two-state risk-neutral moral-hazard model with limited liability $w_L, w_H \ge 0$ and outside option $0$, implementing high effort forces a minimum wage spread $c / (p_H - p_L)$ and leaves the agent a strictly positive exact limited-liability rent $p_L c / (p_H - p_L)$.

Let $(y_L, y_H, p_L, p_H, c)$ be a [two-state limited-liability moral-hazard model](limited-liability-two-action-moral-hazard-model.md) with $0 < p_L < p_H < 1$ and $c > 0$.

**Theorem (Laffont–Martimort Section 4.3).**

1. **IC spread characterization:** A wage pair $(w_L, w_H) \in \mathbb{R}^2$ satisfies incentive compatibility $U(w, H) \ge U(w, L)$ if and only if

    $$
    w_H - w_L \ge \frac{c}{p_H - p_L}.
    $$

2. **Unique optimal limited-liability contract for $H$:** Among all wage pairs $(w_L, w_H) \in \mathbb{R}_+^2$ satisfying limited liability, IR ($U(w, H) \ge 0$), and IC for $H$, the unique contract minimizing expected wage $\mathbb{E}[w \mid H] = w_L + p_H (w_H - w_L)$ is

    $$
    w_L^* = 0, \qquad w_H^* = \frac{c}{p_H - p_L}.
    $$

3. **Minimum expected wage and exact agency rent:** At $(w_L^*, w_H^*)$, expected wage and agency rent are

    $$
    \mathbb{E}[w^* \mid H] = \frac{p_H}{p_H - p_L} c > c, \qquad U(w^*, H) = \mathbb{E}[w^* \mid H] - c = \frac{p_L}{p_H - p_L} c > 0.
    $$

4. **Principal optimality of $H$ over $L$:** Implementing $H$ at $(w_L^*, w_H^*)$ strictly dominates implementing $L$ at $(0, 0)$ if and only if $(p_H - p_L)(y_H - y_L) > \frac{p_H}{p_H - p_L} c$.

**Proof sketch.** Expanding $p_H w_H + (1 - p_H) w_L - c \ge p_L w_H + (1 - p_L) w_L$ gives $(p_H - p_L)(w_H - w_L) \ge c$, proving part 1 since $p_H - p_L > 0$. Writing $\mathbb{E}[w \mid H] = w_L + p_H(w_H - w_L)$ and applying $w_L \ge 0$ and $w_H - w_L \ge c / (p_H - p_L)$ gives the lower bound with unique equality at $w_L^* = 0$, $w_H^* = c / (p_H - p_L)$; at this contract $U(w^*, H) = p_L c / (p_H - p_L) > 0$, so IR holds with strict slack.

## Depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)

## Proof depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)

## Sources

- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.3 (pp. 155–158).
- Robert D. Innes, "Limited liability and incentive contracting with ex-ante action choices", *Journal of Economic Theory* 52(1):45–67, 1990, [doi:10.1016/0022-0531(90)90066-S](https://doi.org/10.1016/0022-0531(90)90066-S), Section 3 (pp. 50–55).
