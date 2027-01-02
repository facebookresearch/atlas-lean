# Presymptomatic transmission fraction of a skew-normal serial interval

**Setting.** In the [branching-process model of case isolation and contact tracing](branching-process-model-of-case-isolation-and-contact-tracing.md), let the incubation period $T > 0$ have any law (a Weibull law in the source) and, given $T$, let the serial interval be skew-normal with location $T$, scale $\omega > 0$ and shape $\alpha \in \mathbb{R}$:

$$S \mid T \sim \mathrm{SN}(\xi = T,\ \omega,\ \alpha).$$

The *presymptomatic transmission fraction* is $\theta = \Pr(S < T)$.

**Proposition (closed form).** $\theta$ does not depend on the law of $T$ or on $\omega$:

$$\theta = \frac12 - \frac{1}{\pi}\arctan \alpha, \qquad \text{equivalently} \qquad \alpha = \cot(\pi \theta) \quad (0 < \theta < 1).$$

## Remarks

For $\theta = 0.15$ and $\theta = 0.30$ the formula gives $\alpha \approx 1.96$ and $\alpha \approx 0.73$; $\theta < 0.01$ requires $\alpha > \cot(0.01\pi) \approx 31.8$. The source correlates $S$ and $T$ in exactly this way, using scale $2$ days and choosing the shape so that less than 1%, 15% or 30% of transmission precedes symptom onset.

The consequence for symptom-based isolation is on the page [Symptom-based isolation cannot bring the effective reproduction number below $R_0\theta$](symptom-based-isolation-cannot-bring-reff-below-r0-theta.md).

## Depends on

- [Branching-process model of case isolation and contact tracing](branching-process-model-of-case-isolation-and-contact-tracing.md)

## Proof sketch

For $Z \sim \mathrm{SN}(0,1,\alpha)$ the distribution function at $0$ is $\Phi(0) - 2\,\mathcal{T}(0,\alpha) = \tfrac12 - \tfrac{1}{\pi}\arctan\alpha$, where $\mathcal{T}$ is Owen's function. Since $(S - T)/\omega \mid T \sim \mathrm{SN}(0,1,\alpha)$, $\Pr(S < T \mid T) = \Pr(Z < 0)$ is constant, which proves the proposition.

## Sources

- J. Hellewell, S. Abbott, A. Gimma, N. I. Bosse, C. I. Jarvis, T. W. Russell, J. D. Munday, A. J. Kucharski, W. J. Edmunds, CMMID COVID-19 working group, S. Funk and R. M. Eggo, *Feasibility of controlling COVID-19 outbreaks by isolation of cases and contacts*, Lancet Glob. Health 8 (2020), e488–e496. <https://doi.org/10.1016/S2214-109X(20)30074-7> (PMCID: PMC7097845). Methods (model description, table of parameters, Figures 1–2).
- A. Azzalini, *A class of distributions which includes the normal ones*, Scand. J. Statist. 12 (1985), 171–178.
