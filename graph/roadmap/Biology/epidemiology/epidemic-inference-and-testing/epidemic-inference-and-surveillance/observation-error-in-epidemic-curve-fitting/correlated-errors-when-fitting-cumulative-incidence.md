# Correlated errors when fitting cumulative incidence

**Transmission and observation model.** Consider an SEIR model in a population of constant size $N$ whose latent period is split into $m$ stages $E_1, \dots, E_m$, each left at rate $m\alpha$ (so the incubation period is Erlang with mean $1/\alpha$ and shape $m$), with infectious period of mean $1/\gamma$ and force of infection

$$\lambda(t) = R_0\,\gamma\, \frac{I(t)}{N}.$$

Let $\Delta N_{E \to I}(t_1, t_2)$ be the number of transitions $E_m \to I$ in $(t_1, t_2]$. For a reporting period $\Delta t$, the true number of new infectious cases is $H_t = \Delta N_{E \to I}(t - \Delta t, t)$, and the reported count is

$$C_t \sim \mathrm{NegBin}\big(\text{mean } \rho H_t,\ \text{size } 1/k\big), \qquad \mathbb{E}[C_t \mid H_t] = \rho H_t, \quad \mathrm{Var}[C_t \mid H_t] = \rho H_t + k\,(\rho H_t)^2,$$

with reporting probability $\rho$ and reporting overdispersion $k \ge 0$. Fitting to cumulative data instead replaces $H_t$ by $\Delta N_{E \to I}(0, t)$.

**Statement (accumulated errors are dependent).** Let $Y_1, Y_2, \dots$ be the per-period count errors (observation minus model prediction), assumed independent with variances $v_s > 0$, and let $Z_t = \sum_{s \le t} Y_s$ be the corresponding errors of cumulative counts. Then for $s < t$ the errors $Z_s$ and $Z_t$ are not independent, so a least-squares or likelihood fit that treats the $Z_t$ as independent, identically distributed errors uses a misspecified error model.

## Remarks

**The source's version.** King, Domenech de Cellès, Magpantay and Rohani write that "the validity of the statistical estimation procedure hinges on the independence of sequential measurement errors, which is clearly violated when observations are accumulated through time" (Section 2), and, with $H_t$ the true and $C_t$ the reported incidence in reporting interval $t$, $C_t = H_t + \epsilon_t$, and $h_t$, $c_t$ the accumulated true and reported incidence: "the errors $c_t - h_t$ are not independent, which is the fundamental problem associated with fitting to cumulative incidence data, irrespective of whether the model for $H_t$ is deterministic or stochastic" (electronic supplementary material, Appendix B). The source states no formula for the covariance or the variance of the accumulated errors. It reports, from its simulation study and its fits to the Ebola data, that fits treating the accumulated errors as independent give overconfident (too narrow) uncertainty for $R_0$ and other parameters and make lack of fit hard to diagnose: its Section 2 is titled "Deterministic models fit to cumulative incidence curves: a recipe for error and overconfidence", and there "failure to account for the non-independence of successive measurement errors leads to an underestimate of parameter uncertainty" (Section 2); on the Ebola data, "estimated confidence intervals are narrower when the cumulative reports are used" (Section 3); and "forecasts based on such approaches are similarly plagued by difficult-to-diagnose overconfidence as well as bias" (Section 4). Its abstract says that with stochastic models fit to raw data "lack of model fit is more readily diagnosed" (Abstract).

## Expansion

Derived here, not stated in the source: for $s < t$, $\mathrm{Cov}(Z_s, Z_t) = \sum_{u \le s}\sum_{w \le t}\mathrm{Cov}(Y_u, Y_w) = \sum_{u \le s} v_u = \mathrm{Var}(Z_s) \gt 0$, since only the diagonal terms $u = w \le s$ survive, and $\mathrm{Corr}(Z_s, Z_t) = \sqrt{\sum_{u \le s} v_u \big/ \sum_{u \le t} v_u}$; the positive covariance is why $Z_s$ and $Z_t$ are not independent. For constant $v_u$, consecutive cumulative errors are strongly positively correlated, $\mathrm{Corr}(Z_{t-1}, Z_t) = \sqrt{(t-1)/t} \to 1$, and $\mathrm{Var}(Z_t) = \sum_{u \le t} v_u$ grows linearly in $t$. Neither holds in general: with $S_t = \sum_{u \le t} v_u$, $\mathrm{Corr}(Z_{t-1}, Z_t) = \sqrt{S_{t-1}/S_t}$, which is $1/\sqrt{101}$ for $v_1 = 1$, $v_2 = 100$; and for $v_u = 2^{-u}$, $\mathrm{Var}(Z_t) = 1 - 2^{-t} \lt 1$ stays bounded in $t$. A fit that treats the $Z_t$ as independent counts each per-period deviation many times.

Derived here, not stated in the source: the negative-binomial moments follow from the gamma–Poisson mixture with shape $1/k$; the Erlang incubation period is the sum of $m$ independent exponential sojourns of rate $m\alpha$; the source uses "the method of stages to allow for a more realistic (Erlang) distribution of the incubation period" (Section 5(b)).

In the source, deterministic models were fitted by least squares to stochastically simulated cumulative incidence and recovered biased $R_0$ with confidence intervals that frequently excluded the truth; fitting the stochastic model with the negative-binomial observation process to raw (non-accumulated) weekly counts reduced bias, quantified forecast uncertainty properly, and exposed misfit through diagnostics such as the lag-one autocorrelation of weekly cases.

## Sources

- A. A. King, M. Domenech de Cellès, F. M. G. Magpantay, P. Rohani, "Avoidable errors in the modelling of outbreaks of emerging pathogens, with special reference to Ebola", Proceedings of the Royal Society B (2015), Section 2 (deterministic models fit to cumulative incidence) and Section 5(b) (model formulation and negative-binomial observation model), and its electronic supplementary material, Appendix B, <https://doi.org/10.1098/rspb.2015.0347> (PMC4426634).
