# Two-state risk-neutral moral-hazard model with limited liability

The two-state risk-neutral limited-liability moral-hazard model isolates agency rents generated purely by nonnegativity bounds on transfers, even when both principal and agent are risk neutral.

A **two-state limited-liability moral-hazard model** consists of:

- binary hidden effort $e \in \{L, H\}$ with effort costs $c(L) = 0$ and $c(H) = c > 0$;
- binary contractible output $y \in \{y_L, y_H\}$ with $y_L < y_H$ and success probabilities $\mathbb{P}(y = y_H \mid H) = p_H$, $\mathbb{P}(y = y_H \mid L) = p_L$ satisfying $0 < p_L < p_H < 1$;
- a risk-neutral agent with outside option $\bar{u} = 0$ and utility $U(w, e) = p_e w_H + (1 - p_e) w_L - c(e)$ from a wage schedule $w = (w_L, w_H) \in \mathbb{R}^2$, and a risk-neutral principal with expected profit $\Pi(w, e) = p_e (y_H - w_H) + (1 - p_e)(y_L - w_L)$;
- the **limited-liability constraint** $w_L \ge 0$ and $w_H \ge 0$.

Implementing high effort $H$ requires individual rationality $U(w, H) \ge 0$ and incentive compatibility $U(w, H) \ge U(w, L)$ (under the standard convention that an indifferent agent chooses the principal's preferred action $H$). The **agency rent** of a contract implementing $H$ is the excess expected payment above effort cost, $\mathbb{E}[w \mid H] - c = U(w, H) \ge 0$.

## Depends on

- [Expected utility of a lottery](../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/expected-utility.md)

## Proof depends on

None.

## Sources

- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Section 4.3 (pp. 155–158).
- Robert D. Innes, "Limited liability and incentive contracting with ex-ante action choices", *Journal of Economic Theory* 52(1):45–67, 1990, [doi:10.1016/0022-0531(90)90066-S](https://doi.org/10.1016/0022-0531(90)90066-S), Section 2 (pp. 46–50).
