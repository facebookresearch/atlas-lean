# Peak prevalence and peak time of the SIR epidemic

Consider the normalized SIR model $\dot S = -\beta S I$, $\dot I = \beta S I - \gamma I$, $\dot R = \gamma I$ with $\beta, \gamma > 0$, $S(0), I(0) > 0$, $S(0) + I(0) + R(0) = 1$, and $R_0 = \beta / \gamma$. Suppose $S(0) > R_0^{-1}$, so that $I$ initially increases.

**Peak height (Equations 34, 37).** $I$ attains its maximum when $S = S_p = R_0^{-1}$, and

$$I_p = I(0) + S(0) - R_0^{-1}\big(1 + \ln(R_0 S(0))\big);$$

for an epidemic started from $S(0) \approx 1$, $I(0) \approx 0$ this gives $I_p \approx 1 - R_0^{-1}(1 + \ln R_0)$, a function of $R_0$ alone.

**Linearizing time change (Equations 39–41).** Define $\tau$ by $d\tau/dt = I(t)$, $\tau(0) = 0$. Then $dS/d\tau = -\beta S$, $dI/d\tau = \beta S - \gamma$, $dR/d\tau = \gamma$ is linear, with solution

$$S = S(0) e^{-\beta\tau}, \qquad I = I(0) + S(0)\big(1 - e^{-\beta\tau}\big) - \gamma\tau, \qquad R = R(0) + \gamma\tau,$$

valid for $0 \le \tau < \int_0^\infty I(s)\, ds$. The peak occurs at $\tau_p = \ln(R_0 S(0)) / \beta$, i.e. at physical time

$$t_p = \int_0^{\tau_p} \frac{d\tau'}{I(0) + S(0)\big(1 - e^{-\beta\tau'}\big) - \gamma\tau'} .$$

## Expansion

Proof prerequisites:

- [Conserved quantity behind the final-size relation](../../kermack-mckendrick-sir-model/susceptible-mul-exp-eq.md)

## Sources

- M. Sadeghi, J. M. Greene, E. D. Sontag, "Universal features of epidemic models under social distancing guidelines", Annual Reviews in Control 51 (2021) 426–440, Appendix A, Equations (33)–(41), <https://doi.org/10.1016/j.arcontrol.2021.04.004> (PMC8063609).
