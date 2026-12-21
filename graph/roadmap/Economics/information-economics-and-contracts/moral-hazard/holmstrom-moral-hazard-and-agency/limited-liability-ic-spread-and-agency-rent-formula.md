# Optimal limited-liability wage spread and agency rent in two-state moral hazard

In the two-action, two-outcome hidden-action agency instance with limited liability $w_L, w_H \ge 0$ and outside option $0$, making high effort a weak best response forces a minimum wage spread $c / (p_H - p_L)$ and a strictly positive lower bound $p_L c / (p_H - p_L)$ on the agent's rent, attained with equality at the minimum-payment contract $(0, c / (p_H - p_L))$.

Consider the [two-action, two-outcome hidden-action agency instance](limited-liability-two-action-moral-hazard-model.md) with $y_L < y_H$, $0 < p_L < p_H < 1$, and $c > 0$.

**Theorem (Optimal limited-liability wage spread and rent).**

1. **Weak best-response spread characterization:** A wage schedule $w = (w_L, w_H) \in \mathbb{R}^2$ makes $H$ a weak best response ($U(w, H) \ge U(w, L)$) if and only if

    $$
    w_H - w_L \ge \frac{c}{p_H - p_L}.
    $$

2. **Minimum-payment limited-liability contract for $H$:** The single-outcome schedule $(w_L^*, w_H^*)$ given by

    $$
    w_L^* = 0, \qquad w_H^* = \frac{c}{p_H - p_L}
    $$

    is minimum-payment for $H$ at outside utility $0$ under limited liability, weak best response, and participation.

3. **Minimum expected payment and limited-liability agency rent:** Every limited-liability schedule $w$ making $H$ a weak best response satisfies $\mathbb{E}[w \mid H] \ge \frac{p_H}{p_H - p_L} c > c$ and $U(w, H) \ge \frac{p_L}{p_H - p_L} c > 0$, with equality attained at $(w_L^*, w_H^*)$:

    $$
    \mathbb{E}[w^* \mid H] = \frac{p_H}{p_H - p_L} c > c, \qquad U(w^*, H) = \mathbb{E}[w^* \mid H] - c = \frac{p_L}{p_H - p_L} c > 0.
    $$

4. **Principal optimality and favorable selection of $H$ over $L$:** The pair $(w^*, H)$ earns strictly higher principal profit than implementing $L$ at $(0, 0)$ if and only if $(p_H - p_L)(y_H - y_L) > \frac{p_H}{p_H - p_L} c$, in which case $H$ is favorably selected under $w^*$ (since $(p_H - p_L)(y_H - y_L) > c$ implies $\Pi(w^*, H) > \Pi(w^*, L)$).

**Proof sketch.** Expanding $w_L + p_H(w_H - w_L) - c \ge w_L + p_L(w_H - w_L)$ gives $(p_H - p_L)(w_H - w_L) \ge c$, proving part 1 since $p_H - p_L > 0$. Writing $\mathbb{E}[w \mid H] = w_L + p_H(w_H - w_L)$ and applying $w_L \ge 0$ and $w_H - w_L \ge c / (p_H - p_L)$ gives the lower bounds $\mathbb{E}[w \mid H] \ge \frac{p_H}{p_H - p_L} c$ and $U(w, H) \ge \frac{p_L}{p_H - p_L} c > 0$, attained at $w_L^* = 0$, $w_H^* = c / (p_H - p_L)$ (where participation at $0$ holds with strict slack). For part 4, comparing expected profits gives

$$
\Pi(w^*, H) - \Pi\bigl((0, 0), L\bigr) = (p_H - p_L)(y_H - y_L) - \frac{p_H}{p_H - p_L} c,
$$

while $\Pi(w^*, H) - \Pi(w^*, L) = (p_H - p_L)(y_H - y_L) - c > 0$ whenever the former is positive because $p_H / (p_H - p_L) > 1$.

## Depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)

## Proof depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)

## Sources

- Paul Dütting, Michal Feldman, and Inbal Talgam-Cohen, "Algorithmic Contract Theory: A Survey", [arXiv:2412.16384v1](https://arxiv.org/abs/2412.16384v1), December 2024, Section 2 (binary-action expected utility and IC), Section 3.1, Proposition 3.1 (profit-maximizing min-pay pairs and canonical favorable tie-breaking), and Section 3.3, Proposition 3.7 (eq. (7), single-outcome min-pay contract for general $0 < p_L < p_H < 1$).
- Paul Dütting, Tim Roughgarden, and Inbal Talgam-Cohen, "Simple versus Optimal Contracts", [arXiv:1808.03713v3](https://arxiv.org/abs/1808.03713v3), Appendix C, Proposition 5 (single-outcome minimum payment $c / (F_{2,j} - F_{1,j})$ for two actions).
- Guoqiang Tian, *Microeconomic Theory IV (ECON 6321)*, Texas A&M University, Lecture Notes (revised January 2026), [ECON 6321 Lecture Notes (January 2026)](https://people.it.tamu.edu/~gtian/Lecture%20Notes%20for%20ECON%20632-2026-01.pdf), Section 17.2.4 (eqs. (17.2.10) and (17.2.12), p. 94) and Section 17.3.1, Proposition 17.3.1 (eqs. (17.3.18)–(17.3.20) at $l = 0$, pp. 96–99; stated in the symmetric parameterization $p_L = 1 - p_H$ of Section 17.2.1, p. 90).
- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.3 (pp. 155–158).
