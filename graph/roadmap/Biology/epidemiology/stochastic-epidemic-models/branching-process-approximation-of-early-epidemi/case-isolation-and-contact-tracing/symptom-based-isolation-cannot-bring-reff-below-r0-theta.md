# Symptom-based isolation cannot bring the effective reproduction number below $R_0\theta$

**Setting.** Use the setting of [the presymptomatic transmission fraction of a skew-normal serial interval](presymptomatic-transmission-fraction-and-the-limit-of-symptom-based-isolation.md): the [branching-process model of case isolation and contact tracing](branching-process-model-of-case-isolation-and-contact-tracing.md) with $S \mid T \sim \mathrm{SN}(T,\omega,\alpha)$ and $\theta = \Pr(S < T)$. By the proposition of that page, $\Pr(S < T \mid T) = \theta$ almost surely.

**Proposition (isolation floor).** Suppose every case is symptomatic and there is no quarantine of asymptomatic contacts, so that $\tau_i - t_i \ge T_i$ for every case, whatever $\rho$ and $D$. Then

$$R_{\mathrm{eff}} \ge R_0\, \theta .$$

In particular, if $R_0 \theta > 1$, no combination of tracing probability and isolation delay makes the controlled branching process subcritical.

## Remarks

With $R_0 = 3.5$ and $\theta = 0.3$ the floor is $1.05$, consistent with the source's finding that high presymptomatic transmission defeats isolation and tracing at large $R_0$.

## Depends on

- [Presymptomatic transmission fraction of a skew-normal serial interval](presymptomatic-transmission-fraction-and-the-limit-of-symptom-based-isolation.md)
- [Branching-process model of case isolation and contact tracing](branching-process-model-of-case-isolation-and-contact-tracing.md)

## Proof sketch

$\tau_i - t_i \ge T_i$ gives $q(T_i, \tau_i - t_i) \ge \Pr(S < T_i \mid T_i) = \theta$, so $R_{\mathrm{eff}} = R_0\,\mathbb{E}[q] \ge R_0\theta$, with $q$ and the formula for $R_{\mathrm{eff}}$ from the model page.

## Sources

- J. Hellewell, S. Abbott, A. Gimma, N. I. Bosse, C. I. Jarvis, T. W. Russell, J. D. Munday, A. J. Kucharski, W. J. Edmunds, CMMID COVID-19 working group, S. Funk and R. M. Eggo, *Feasibility of controlling COVID-19 outbreaks by isolation of cases and contacts*, Lancet Glob. Health 8 (2020), e488–e496. <https://doi.org/10.1016/S2214-109X(20)30074-7> (PMCID: PMC7097845). Methods (model description, table of parameters, Figures 1–2).
- C. Fraser, S. Riley, R. M. Anderson and N. M. Ferguson, *Factors that make an infectious disease outbreak controllable*, Proc. Natl. Acad. Sci. USA 101 (2004), 6146–6151. <https://doi.org/10.1073/pnas.0307506101>
