# Constant reporting leaves the naive R0 unbiased

When only a fraction of cases is reported, the reproduction number $R_0$ can be estimated from the observed counts while ignoring reporting, or from counts corrected by their reporting fractions. This page asks how the two estimates compare when the reporting fraction is the same on every day.

Let $M_0, M_1, \dots, M_T \ge 0$ be observed case counts and $q_0,\dots,q_T > 0$ the reporting fractions, so that the true counts are $M_t/q_t$. Let $p = (p_1,\dots,p_k)$ be a known serial interval, where $k$ is its maximal length and $p_j$ is the probability that an infectee presents with symptoms $j$ days after the infector. Compare the naive estimator $\hat R_0$, which ignores reporting,

$$\hat R_0 = \frac{\sum_{t=1}^{T} M_t}{\sum_{t=1}^{T}\sum_{j=1}^{\min(k,t)} p_j M_{t-j}},$$

with the reporting-corrected estimator $\tilde R_0$ of the thinned Poisson renewal likelihood,

$$\tilde R_0 = \frac{\sum_{t=1}^{T} M_t/q_t}{\sum_{t=1}^{T}\sum_{j=1}^{\min(k,t)} p_j M_{t-j}/q_{t-j}},$$

assuming all denominators are positive.

**Proposition.** If $q_t = q$ for all $t$, then $\hat R_0 = \tilde R_0$.

## Depends on

- [Thinned Poisson renewal likelihood with a reporting fraction](thinned-poisson-renewal-likelihood-with-a-reporting-fraction.md)

## Proof depends on

None.

## Expansion

With constant $q$, the factor $1/q$ cancels between numerator and denominator of $\tilde R_0$, giving the proposition: a uniform under-reporting rate is invisible to the ratio estimator.

## Sources

- Laura F. White, Marcello Pagano, "Reporting errors in infectious disease outbreaks, with an application to Pandemic Influenza A/H1N1", *Epidemiologic Perspectives & Innovations* 7:12 (2010), Proposition 1 (Methods, "Estimation of $R_0$") and Appendix (Proof of Proposition 1). <https://doi.org/10.1186/1742-5573-7-12>. PMCID: PMC3018365.
