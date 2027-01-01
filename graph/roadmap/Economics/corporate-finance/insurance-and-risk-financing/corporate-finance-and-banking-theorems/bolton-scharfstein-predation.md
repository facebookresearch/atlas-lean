# Bolton-Scharfstein termination threat and predation

When cash flows are unverifiable, the optimal financing contract threatens to cut off refinancing after a low report; this curbs diversion but rewards a rival for predation, and the contract must trade the two off.

**Setting.** In each of two periods a firm with no wealth needs outside funds $F>0$ and earns $\pi_H$ with probability $\theta\in(0,1)$ or $\pi_L$ otherwise, independently, where $0\le\pi_L<F<\bar{\pi}=\theta\pi_H+(1-\theta)\pi_L$. Cash flows are observed only by the firm; the investor is risk neutral with zero discounting. A contract specifies repayments $R_i\le\pi_i$ and refinancing probabilities $\beta_i\in[0,1]$ after report $i\in\{L,H\}$; in period 2 a refinanced firm pays $\pi_L$, the most that it can be made to pay. False reports are downward only: a firm with cash flow $\pi_L$ cannot report $\pi_H$, for instance because $R_H>\pi_L$.

**Theorem (Bolton and Scharfstein 1990, two-period version).**

1. With downward false reports only, truthful reporting holds iff $R_H-R_L\le(\beta_H-\beta_L)(\bar{\pi}-\pi_L)$. Under the source's financing viability and contracting conditions, an optimal truthful contract can be taken with $\beta_H=1$, $R_L=\pi_L$ and this constraint binding. In the displayed two-period setup viability requires the maximum truthful net repayment $\pi_L+\theta(\bar\pi-F)$ to cover $F$; the investor's break-even condition then forces $\beta_L<1$, and the optimal $\beta_L$ is the largest value satisfying it.
2. Suppose a rival can, at private cost $k>0$, lower the first-period success probability from $\theta$ to $\theta'<\theta$ and gains $G>0$ if the firm is not refinanced. Predation pays iff $(\theta-\theta')(\beta_H-\beta_L)G\ge k$. Deterring predation therefore caps the sensitivity $\beta_H-\beta_L$, which by part 1 caps $R_H-R_L$; the optimal contract balances diversion against predation and may accept predation.

## Expansion

- Write the incentive constraint comparing truthful and false low reports, using that the firm keeps $\bar{\pi}-\pi_L$ when refinanced.
- Show that raising $\beta_H$ and setting $R_L=\pi_L$ relaxes both constraints, then solve the linear break-even condition for $\beta_L$.
- Compute the change in exit probability induced by predation, $(\theta-\theta')(\beta_H-\beta_L)$, and compare the rival's gain with its cost.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Bolton, D. S. Scharfstein, A Theory of Predation Based on Agency Problems in Financial Contracting, American Economic Review 80 (1990) 93–106; [Columbia Business School research record](https://business.columbia.edu/faculty/research/theory-predation-based-agency-problems-financial-contracting)
