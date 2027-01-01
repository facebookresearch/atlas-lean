# Direct age-standardized incidence rate

Partition a population into age groups $i = 1, \dots, k$. In group $i$ let $d_i$ be the number of
incident cases and $Y_i > 0$ the person-years at risk, so that the **age-specific incidence rate** is
$\hat\lambda_i = d_i / Y_i$. Let $w_1, \dots, w_k \ge 0$ with $\sum_i w_i = 1$ be the age distribution
of a fixed standard population (for example the world standard population). The **directly
age-standardized rate** is the [directly standardized rate](../../../population-dynamics/structured-population-models-and-demography/life-tables-and-direct-standardization/directly-standardized-rate-eq-crude-rate.md) of the
rates $\hat\lambda_i$ under the standard sizes $w_i$; since $\sum_i w_i = 1$ it is the weighted sum

$$\mathrm{ASR} \;=\; \sum_{i=1}^k w_i\, \hat\lambda_i \;=\; \sum_{i=1}^k w_i \frac{d_i}{Y_i},$$

usually reported per $10^5$ or $10^6$ person-years.

**Theorem.** Let the age groups form a finite set, let $w_i \ge 0$ with $\sum_i w_i = 1$, let $Y_i > 0$ and $\lambda_i \ge 0$ be the person-years and the true incidence rates of the study population, and let the case counts $d_i$, with values in $\{0, 1, 2, \dots\}$, be independent random variables on a probability space, $d_i \sim \mathrm{Poisson}(\lambda_i Y_i)$. Then:

- for every outcome, $\mathrm{ASR} = \sum_i w_i\, d_i / Y_i$, and $\mathrm{ASR}$ is square-integrable;
- $\mathbb{E}\,\mathrm{ASR} = \sum_i w_i \lambda_i$, which is the crude rate the standard population would have under the study population's age-specific rates, so $\mathrm{ASR}$ is an unbiased estimator of it;
- the variance of $\mathrm{ASR}$ and its plug-in estimator are

    $$\operatorname{Var}(\mathrm{ASR}) \;=\; \sum_{i} \frac{w_i^2\, \lambda_i}{Y_i},
    \qquad \widehat{\operatorname{Var}}(\mathrm{ASR}) \;=\; \sum_{i} \frac{w_i^2\, d_i}{Y_i^2},$$

    and $\widehat{\operatorname{Var}}(\mathrm{ASR})$ is integrable with expectation $\operatorname{Var}(\mathrm{ASR})$, so it is an unbiased estimator of it;
- for a second population with person-years $Y'_i > 0$, true rates $\lambda'_i \ge 0$ and case counts $d'_i \sim \mathrm{Poisson}(\lambda'_i Y'_i)$ on a probability space of its own (its counts need not be independent), and $\mathrm{ASR}'$ its rate standardized to the same standard: if $\lambda' = \lambda$ then $\mathbb{E}\,\mathrm{ASR}' = \mathbb{E}\,\mathrm{ASR}$, whatever the person-years $Y$ and $Y'$, that is, whatever the two age structures; and if $\lambda_i \le \lambda'_i$ for every $i$ then $\mathbb{E}\,\mathrm{ASR} \le \mathbb{E}\,\mathrm{ASR}'$.

## Proof sketch

For the second population, the law of $d'_i$ gives
$\mathbb{E}|d'_i| = \lambda'_i Y'_i < \infty$: this is the first absolute moment of the
Poisson law, also when its mean is zero. Each $(w_i/Y'_i)d'_i$ is therefore integrable, as is
their finite sum $\mathrm{ASR}'$, without any independence assumption.

Linearity of expectation gives unbiasedness and the comparison, and independence with
$\operatorname{Var}(d_i) = \lambda_i Y_i$ gives the variance; $\mathbb{E}[d_i] = \lambda_i Y_i$ makes the
plug-in variance unbiased.

## Remarks

The source's claims beyond the statement above. The childhood cancer registry study weights
age-specific incidence rates by the world standard population. It uses three age groups for
ages 0–14 and includes a fourth for ages 0–19. It calls the resulting rate WSR (here
$\mathrm{ASR}$) and uses ASR for an age-specific rate. See Steliarova-Foucher, Colombet, Ries
et al. (2017), Methods, Statistical analysis (not read; unverified).

## See also

- [Directly standardized rate is the crude rate with the standard's sizes](../../../population-dynamics/structured-population-models-and-demography/life-tables-and-direct-standardization/directly-standardized-rate-eq-crude-rate.md)

## Sources

- E. Steliarova-Foucher, M. Colombet, L. A. G. Ries et al., "International incidence of childhood cancer, 2001-10: a population-based registry study", *The Lancet Oncology* 18 (2017), <https://doi.org/10.1016/S1470-2045(17)30186-9> (PMC5461370), "Statistical analysis" (age-specific rates as cases over person-years; standardized rates as the weighted average of three or four age-specific rates with world standard population weights).
- GBD 2017 Inflammatory Bowel Disease Collaborators. The global, regional, and national burden of inflammatory bowel disease in 195 countries and territories, 1990-2017. *The Lancet Gastroenterology and Hepatology* 5:17-30 (2020), Methods. DOI <https://doi.org/10.1016/S2468-1253(19)30333-4>. PMCID PMC7026709.
