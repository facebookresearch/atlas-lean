# Vaccine efficacy as one minus the incidence rate ratio

Let $\lambda_v\ge0$ and $\lambda_p>0$ be the incidence rates in the vaccine and control arms of a trial, measured per unit of person-time at risk. The **vaccine efficacy** is one minus the incidence rate ratio:

$$\mathrm{VE}=1-\mathrm{IRR}=1-\frac{\lambda_v}{\lambda_p}.$$

The formula is defined for all real rates by the convention $t/0=0$; it gives $1$ at $\lambda_p=0$, where the incidence rate ratio is not interpreted as a trial estimand.

## Remarks

For $\lambda_p>0$ and $\lambda_v\ge0$, the [range of vaccine efficacy](image2-vaccine-efficacy.md) is $(-\infty,1]$. Equal incidence rates give zero efficacy; a zero vaccine-arm rate gives complete protection.

In the two-arm Poisson model, let $T_v,T_p>0$ be the person-times at risk and let $X_v,X_p$ be independent Poisson case counts with means $\lambda_v T_v,\lambda_p T_p$. For $X_p>0$, see the [maximum likelihood estimates of both rates](sep-is-max-on-likelihood.md), the [reparametrization by efficacy and control-arm rate](bij-on-reparam.md), and the [maximum likelihood estimate of efficacy](sep-is-max-on-likelihood-vaccine-efficac.md), including the [boundary estimate](vaccine-efficacy-estimate-eq-one-iff.md) when $X_v=0<X_p$. On the space $\lambda_v,\lambda_p>0$, a [maximum exists exactly when both arms have cases](exists-is-max-on-likelihood-ioi-iff.md). If $X_v=0$, the [supremum is approached as $(\lambda_v,\lambda_p)\to(0,X_p/T_p)$](is-lub-likelihood-ioi-of-eq-zero.md) but is not attained. These are results of the Poisson model.

The [conditional binomial law](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/has-law-cond-binomial.md) underlies the [beta-binomial analysis](beta-binomial-posterior-for-vaccine-efficacy.md).

The source's claims beyond the statement above. Polack et al. estimated efficacy as $100(1-\mathrm{IRR})$ percent, using cases per 1,000 person-years (“Statistical Analysis”). The first row of Table 2 reports 8 vaccine-arm cases in 2.214 thousand person-years and 162 control-arm cases in 2.222 thousand person-years, giving the reported 95.0% efficacy.

## Sources

- F. P. Polack, S. J. Thomas, N. Kitchin et al., "Safety and Efficacy of the BNT162b2 mRNA Covid-19 Vaccine", *New England Journal of Medicine* 383 (2020), <https://doi.org/10.1056/NEJMoa2034577> (PMC7745181), "Statistical Analysis" (vaccine efficacy estimated by $100 \times (1 - \mathrm{IRR})$ with rates per 1000 person-years) and Table 2.
