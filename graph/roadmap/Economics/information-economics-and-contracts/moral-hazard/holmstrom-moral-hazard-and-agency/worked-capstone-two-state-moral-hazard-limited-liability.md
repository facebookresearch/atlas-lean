# Worked capstone: two-state moral-hazard contract under limited liability

In the two-action, two-outcome hidden-action agency instance with $y \in \{0, 10\}$, effort costs $c(L) = 0$ and $c(H) = 1$, success probabilities $p_H = 3/4$ and $p_L = 1/4$, outside option $0$, and limited liability $w_L, w_H \ge 0$, the unique optimal contract is $(w_L, w_H) = (0, 2)$ with expected wage $3/2$ and exact agency rent $1/2$.

Instantiate the [two-action, two-outcome hidden-action agency instance](limited-liability-two-action-moral-hazard-model.md) with $y_L = 0$, $y_H = 10$, $p_H = 3/4$, $p_L = 1/4$, $c(L) = 0$, $c(H) = 1$, and outside option $\bar{u} = 0$. Expected rewards are $\mathbb{E}[y \mid H] = \frac{3}{4} \cdot 10 = \frac{15}{2}$ and $\mathbb{E}[y \mid L] = \frac{1}{4} \cdot 10 = \frac{5}{2}$, giving first-best surpluses $S(H) = \frac{13}{2}$ and $S(L) = \frac{5}{2}$.

**Theorem (Worked Capstone: Limited Liability).** Under limited liability ($w_L \ge 0$ and $w_H \ge 0$):

1. Action $H$ is a weak best response if and only if $(3/4 - 1/4)(w_H - w_L) \ge 1$, i.e., $w_H - w_L \ge 2$.
2. The unique minimum-payment limited-liability schedule for $H$ at outside utility $0$ is $(w_L^*, w_H^*) = (0, 2)$, yielding

    $$
    \mathbb{E}[w^* \mid H] = \frac{3}{4}(2) + \frac{1}{4}(0) = \frac{3}{2} > c(H) = 1,
    $$

    and exact limited-liability agency rent

    $$
    U(w^*, H) = \frac{3}{2} - 1 = \frac{1}{2} > 0.
    $$

3. At $(0, 2)$, both $L$ and $H$ are weak best responses ($U(w^*, L) = \frac{1}{4}(2) = \frac{1}{2} = U(w^*, H)$), and $H$ is favorably selected ($\Pi(w^*, H) = 6 > 2 = \Pi(w^*, L)$); moreover $\Pi(w^*, H) = 6$ strictly exceeds the profit $\frac{5}{2}$ from implementing $L$ at $(0, 0)$, so $(0, 2)$ with $H$ maximizes principal profit over all limited-liability contracts and participating weak best responses.

**Proof sketch.** Apply the [general two-state limited-liability formula](limited-liability-ic-spread-and-agency-rent-formula.md) with $c = 1$, $p_H = 3/4$, $p_L = 1/4$: $c / (p_H - p_L) = 1 / (1/2) = 2$, expected wage $(3/4)/(1/2) = 3/2$, agency rent $(1/4)/(1/2) = 1/2$, and $(p_H - p_L)(y_H - y_L) = 5 > 3/2$ confirms $H$ is favorably selected and strictly beats $L$.

## Depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)

## Proof depends on

- [Optimal limited-liability wage spread and agency rent in two-state moral hazard](limited-liability-ic-spread-and-agency-rent-formula.md)

## Sources

- Guoqiang Tian, *Microeconomic Theory IV (ECON 6321)*, Texas A&M University, Lecture Notes (revised January 2026), [ECON 6321 Lecture Notes (January 2026)](https://people.it.tamu.edu/~gtian/Lecture%20Notes%20for%20ECON%20632-2026-01.pdf), Section 17.2.4 (eq. (17.2.12), p. 94) and Section 17.3.1, Proposition 17.3.1 (eqs. (17.3.18)–(17.3.20), pp. 96–99; evaluated at $\bar{S} = 10, S = 0, \pi_1 = 3/4, \pi_0 = 1/4, \psi = 1, l = 0$).
- Paul Dütting, Michal Feldman, and Inbal Talgam-Cohen, "Algorithmic Contract Theory: A Survey", [arXiv:2412.16384v1](https://arxiv.org/abs/2412.16384v1), December 2024, Section 3.1, Proposition 3.1 (profit-maximizing min-pay contract and canonical tie-breaking) and Section 3.3, Proposition 3.7 (single-outcome payment for binary actions).
- Paul Dütting, Tim Roughgarden, and Inbal Talgam-Cohen, "Simple versus Optimal Contracts", [arXiv:1808.03713v3](https://arxiv.org/abs/1808.03713v3), Appendix C, Proposition 5.
- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.3 (pp. 155–158, limited-liability rent calculation).
