# Two-state risk-neutral moral-hazard model with limited liability

Specializing the finite hidden-action agency model to two effort levels and two observable outcomes isolates agency rents generated purely by nonnegativity bounds on transfers, even when both principal and agent are risk neutral.

Given outcome rewards $y_L < y_H$, success probabilities $0 < p_L < p_H < 1$, and high-effort cost $c > 0$, the **two-action, two-outcome hidden-action agency instance** specifies a finite hidden-action model with:

- action set $A = \{L, H\}$ with nonnegative effort costs $c(L) = 0$ and $c(H) = c > 0$;
- two observable outcomes $O = \{0, 1\}$ (failure $0$ with gross reward $y_L$ and success $1$ with gross reward $y_H$) and conditional outcome laws $\mathbb{P}(1 \mid e) = p_e$, $\mathbb{P}(0 \mid e) = 1 - p_e$ for $e \in \{L, H\}$;
- for any wage schedule $w = (w_L, w_H) \in \mathbb{R}^2$ (writing $w_L = w(0)$ and $w_H = w(1)$), expected payment $\mathbb{E}[w \mid e] = w_L + p_e(w_H - w_L)$, risk-neutral agent utility $U(w, e) = \mathbb{E}[w \mid e] - c(e)$, and risk-neutral principal profit $\Pi(w, e) = \mathbb{E}[y \mid e] - \mathbb{E}[w \mid e]$.

In this instance:

- **Limited liability** requires $w_L \ge 0$ and $w_H \ge 0$.
- **Participation** (individual rationality) at outside utility $\bar{u} = 0$ requires $U(w, e) \ge 0$.
- **Weak best response** (incentive compatibility) for $H$ requires $U(w, H) \ge U(w, L)$, which permits $H$ as an optimal agent action without itself resolving ties between $H$ and $L$; **favorable selection** resolves ties in favor of the principal's expected profit rather than unconditionally in favor of $H$, requiring that $H$ be a weak best response to $w$ and satisfy $\Pi(w, H) \ge \Pi(w, e)$ for every weak best response $e \in \{L, H\}$ to $w$.
- A wage schedule $w$ is **minimum-payment** for target action $H$ at outside utility $0$ if it satisfies limited liability, weak best response for $H$, and participation at $0$, and minimizes $\mathbb{E}[w \mid H]$ among all schedules meeting those constraints. Its **agency rent** is $U(w, H) = \mathbb{E}[w \mid H] - c \ge 0$.

## Depends on

- [Model](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/model.md)
- [Payment](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/payment.md)
- [Payment fin two](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/payment-fin-two.md)
- [Agent Utility](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/agent-utility.md)
- [Profit](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/profit.md)
- [Limited Liability](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/limited-liability.md)
- [Participates](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/participates.md)
- [Best Response](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/best-response.md)
- [Selected](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/selected.md)
- [Is Min Pay](../../../../GameTheory/mechanism-design/hidden-action-and-observable-outcomes/is-min-pay.md)
- [Expected utility of a lottery](../../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/expected-utility.md)

## Proof depends on

None.

## Sources

- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.3 (pp. 155–158).
- Paul Dütting, Tim Roughgarden, and Inbal Talgam-Cohen, "Simple versus Optimal Contracts", *Proceedings of the 2019 ACM Conference on Economics and Computation (EC '19)*, pp. 369–387, 2019, [doi:10.1145/3328526.3329591](https://doi.org/10.1145/3328526.3329591), Section 2 and Appendix A (finite hidden-action agency model, principal-favorable tie-breaking, and minimum expected payment).
