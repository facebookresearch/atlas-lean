# Hypothesis-removal check: dropping limited liability eliminates agency rent

Dropping limited liability in the worked two-state moral-hazard capstone permits negative low-output transfers; the contract $(w_L, w_H) = (-1/2, 3/2)$ at which both IR and IC bind reduces expected wage from $3/2$ to $1 = c(H)$ and eliminates the $1/2$ agency rent completely.

Keep every parameter of the [worked two-state moral-hazard capstone](worked-capstone-two-state-moral-hazard-limited-liability.md) unchanged ($y \in \{0, 10\}$, $p_H = 3/4$, $p_L = 1/4$, $c(L) = 0$, $c(H) = 1$, outside option $\bar{u} = 0$, risk-neutral agent), but **drop the limited-liability constraint** so that arbitrary real transfers $(w_L, w_H) \in \mathbb{R}^2$ (allowing $w_L < 0$) are admissible.

**Theorem (Hypothesis-Removal Check).**

1. **Exact rent elimination:** The contract $(w_L, w_H) = (-1/2, 3/2)$ is the unique schedule at which both weak best response ($w_H - w_L = 3/2 - (-1/2) = 2$) and participation at outside utility $0$ bind with equality:

    $$
    \mathbb{E}[w \mid H] = \frac{3}{4}\left(\frac{3}{2}\right) + \frac{1}{4}\left(-\frac{1}{2}\right) = \frac{9 - 1}{8} = 1 = c(H), \qquad U(w, H) = 0 = \bar{u}.
    $$

    Every unrestricted wage pair with $\frac{3}{4} w_H + \frac{1}{4} w_L = 1$ and $w_H - w_L \ge 2$ attains the same minimum expected payment $1$, zero agency rent (down from $1/2$), and full first-best principal profit $15/2 - 1 = 13/2$ (up from $6$).
2. **Strict IC at zero rent:** In particular, for every $\varepsilon > 0$, the unrestricted wage schedule

    $$
    w_L^\varepsilon = -\frac{1}{2} - \frac{3\varepsilon}{4}, \qquad w_H^\varepsilon = \frac{3}{2} + \frac{\varepsilon}{4}
    $$

    achieves exact participation ($U(w^\varepsilon, H) = 0$, expected payment $1$, zero agency rent) together with **strict** incentive compatibility ($U(w^\varepsilon, L) = -\varepsilon/2 < 0$), showing that the limited-liability hypothesis $w_L \ge 0$ is strictly necessary for the positive agency rent $1/2$.

**Proof sketch.** Solving the two linear equalities $\frac{3}{4} w_H + \frac{1}{4} w_L = 1$ (binding IR) and $w_H - w_L = 2$ (binding IC) uniquely yields $w_L = 1 - \frac{3}{4}(2) = -1/2$ and $w_H = 3/2$. Direct substitution checks the strict-IC perturbation:

$$
\frac{3}{4} w_H^\varepsilon + \frac{1}{4} w_L^\varepsilon = 1, \qquad \frac{1}{4} w_H^\varepsilon + \frac{3}{4} w_L^\varepsilon = -\frac{\varepsilon}{2} < 0.
$$

## Depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)
- [Worked capstone: two-state moral-hazard contract under limited liability](worked-capstone-two-state-moral-hazard-limited-liability.md)

## Proof depends on

- [Two-state risk-neutral moral-hazard model with limited liability](limited-liability-two-action-moral-hazard-model.md)

## Sources

- Jean-Jacques Laffont and David Martimort, *The Theory of Incentives: The Principal-Agent Model*, Princeton University Press, 2002, [doi:10.2307/j.ctv7h0rwr](https://doi.org/10.2307/j.ctv7h0rwr), Chapter 4, Sections 4.2–4.3 (pp. 153–158, risk-neutral first-best vs. limited-liability benchmark).
