# Pre-detection reproduction ratio and the critical tracing probability

**Setting.** In an emerging epidemic described by a branching process, an infected individual has a latent period ending at time-since-infection $\tau_{\mathrm{lat}}$ and is infectious until $\tau_{\mathrm{inf}}$, producing new infections at rate $\beta$ until it is detected; detection time is gamma-distributed with mean $1$ (time is measured in units of the mean detection time) and shape $\alpha$ ($\alpha = 1$ exponential, $\alpha = \infty$ fixed). Let $R_0$ be the basic reproduction ratio without control, $R_0^{\mathrm{pre}}$ the part of $R_0$ produced before symptom-based detection, and $c \in [0,1]$ the factor by which isolation reduces transmission after detection.

**Decomposition.** Symptom-based isolation gives

$$R = R_0^{\mathrm{pre}} + c\,\big(R_0 - R_0^{\mathrm{pre}}\big).$$

Contact tracing with quarantine reduces pre-detection transmission to $R_{\mathrm{pre}} \le R_0^{\mathrm{pre}}$, so

$$R_q = R_{\mathrm{pre}} + c\,\big(R_0 - R_{\mathrm{pre}}\big).$$

With complete isolation ($c = 0$), $R_q = R_{\mathrm{pre}}$, and tracing is effective if and only if $R_{\mathrm{pre}} < 1$.

**Critical tracing probability.** As in the source's section "The Model", assume $R_0^{\mathrm{pre}} > 1$ (otherwise tracing would not be needed). Each contact is traceable independently with probability $p_c$, once, forwards (infector to infectee) or backwards. The critical tracing probability $p_c^*$ is the proportion of contacts that need to be traced to achieve $R_{\mathrm{pre}} = 1$ (for $c = 0$).

**Proposition (forward tracing).** In the source's special cases with a short infectious period or a fixed detection time (its panels 2A, 2B and 2D), the proportion of contacts to be traced is at least $1 - 1/R_0^{\mathrm{pre}}$, that is, $p_c^* \ge 1 - 1/R_0^{\mathrm{pre}}$. The lower limit is attained through forward tracing: if every infectee that is traceable via its infector is quarantined before the end of its latent period, then

$$R_{\mathrm{pre}} = (1 - p_c)\,R_0^{\mathrm{pre}}, \qquad p_c^* = 1 - \frac{1}{R_0^{\mathrm{pre}}} .$$

In the source's fourth special case (its panel 2C), with a variable detection time and a long infectious period, effective contact tracing requires a proportion of contacts smaller than $1 - 1/R_0^{\mathrm{pre}}$ to be traced if the latent period is large enough.

## Remarks

The source's claims beyond the statement above. Klinkenberg, Fraser and Heesterbeek (2006), Introduction: "For tracing to be effective, $R_q$ should be smaller than 1, so $R_{\mathrm{pre}}$ should be smaller than $(1-c)/(1-cR_0)$, a threshold value determined by $c$ and $R_0$". The threshold does not hold as printed (see the Expansion).

## Expansion

Prove (derived, not stated in the source) that, for $c < 1$, $R_q = R_{\mathrm{pre}} + c\,(R_0 - R_{\mathrm{pre}}) < 1$ holds if and only if $R_{\mathrm{pre}} < (1 - cR_0)/(1 - c)$; that this threshold is positive only when $cR_0 < 1$, so that for $cR_0 \ge 1$ no $R_{\mathrm{pre}} \ge 0$ gives $R_q < 1$; and that for $c = 1$, $R_q = R_0$ whatever $R_{\mathrm{pre}}$.

## Sources

- D. Klinkenberg, C. Fraser, H. Heesterbeek, "The effectiveness of contact tracing in emerging epidemics", PLoS ONE 1 (2006) e12, sections "Introduction", "The Model" and "Single-step tracing without delays", <https://doi.org/10.1371/journal.pone.0000012> (PMC1762362).
