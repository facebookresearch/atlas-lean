# Two-compartment biphasic decay and its identifiable combinations

**Model.** Let $E_1(t)$ and $E_2(t)$ be the labile and resistant pathogen populations in an environmental compartment, $E = E_1 + E_2$, and $u(t) \ge 0$ a known input (shedding). With decay rates $\theta_1, \theta_2$, dormancy rate $\delta_1$ (labile to resistant), resuscitation rate $\delta_2$ (resistant to labile), labile fraction $\eta$ of the input, and initial conditions (with $\theta_1, \theta_2 > 0$, $\delta_1, \delta_2 \ge 0$, $\omega > 0$, $0 < \rho \le 1$, and $0 < \eta \le 1$ when $E_1$ is observed with input) $E_1(0) = \rho\omega$, $E_2(0) = (1-\rho)\omega$,

$$\dot E_1 = -(\theta_1 + \delta_1)E_1 + \delta_2E_2 + \eta u, \qquad \dot E_2 = \delta_1E_1 - (\theta_2 + \delta_2)E_2 + (1-\eta)u .$$

Three submodels correspond to biological hypotheses: population heterogeneity ($\delta_1 = \delta_2 = 0$, $E$ observed), hardening-off ($\delta_2 = 0$, $\eta = 1$, $E$ observed) and viable-but-not-culturable ($\eta = 1$, $\theta_1 = \theta_2$, only the culturable $E_1$ observed).

**Proposition 1 (biphasic form).** Assume the system matrix has distinct eigenvalues, $(\theta_1 + \delta_1 - \theta_2 - \delta_2)^2 + 4\delta_1\delta_2 > 0$, and $\theta_1 \ne \theta_2$ when $E$ is observed, $\delta_2 \ne 0$ when $E_1$ is observed. Then each observed curve $Y \in \{E, E_1\}$ has the form

$$Y(t) = d\big(c\,e^{-at} + (1-c)\,e^{-bt}\big) + \int_0^t\big(h\,e^{-a(t-s)} + (1-h)\,e^{-b(t-s)}\big)\upsilon(s)\,ds,$$

with $\upsilon = u$ for $Y = E$ and $\upsilon = \eta u$ for $Y = E_1$, where $a > b > 0$ are the negatives of the eigenvalues of the system matrix:

$$a + b = \theta_1 + \theta_2 + \delta_1 + \delta_2, \qquad ab = (\theta_1 + \delta_1)(\theta_2 + \delta_2) - \delta_1\delta_2 .$$

For $Y = E$: $d = \omega$ and $ca + (1-c)b = \rho\theta_1 + (1-\rho)\theta_2$. For $Y = E_1$: $d = \rho\omega$ and $ca + (1-c)b = \theta_1 + \delta_1 + \delta_2(1 - 1/\rho)$.

**Proposition 2.** Assume in addition $c \notin \{0, 1\}$. Then the apparent parameters $a, b, c, d$ are identifiable from the unforced curve $Y$ (the curve with $u \equiv 0$). With $a, b, c, d$ known, $h$ is identifiable from the curve $Y$ obtained, with the same parameters and initial conditions, under a measured input $\upsilon \not\equiv 0$.

The source's Proposition 2 asserts that the combinations $a, b, c, d$ and $h$ of its Proposition 1 are identifiable, and its Proposition 1 sets aside degenerate parameter values without listing them. The page's Proposition 1 names its nondegeneracy conditions, and these do not exclude $c \in \{0, 1\}$, where one exponential drops out of the free response: at $\theta_1 = 2$, $\rho = 1$, $\delta_1 = \delta_2 = 0$ and $u \equiv 0$, $E(t) = \omega e^{-2t}$ for every $\theta_2 < 2$, so $b$ is not determined. The page therefore adds $c \notin \{0, 1\}$. With a measured input, a single forced curve need not determine all five apparent parameters even then: under population heterogeneity with $u(t) = e^{-2t}$, the parameter sets $\theta_1 = 3$, $\theta_2 = 1$, $\rho = 1/4$, $\omega = 2$, $\eta = 1/2$ and $\theta_1 = 4$, $\theta_2 = 1$, $\rho = 1/6$, $\omega = 2$, $\eta = 2/3$ both give $E(t) = 2e^{-t}$, with apparent parameters $(a, b, c, d, h) = (3, 1, 1/4, 2, 1/2)$ and $(4, 1, 1/6, 2, 2/3)$, and both satisfy every hypothesis above. The source's statement covers only generic parameter values and inputs, so the page splits it as above: $a, b, c, d$ from the unforced curve, then $h$ from a forced one.

**Proposition 3.** The full model is structurally unidentifiable from $E$ (if $\theta_1 \ne \theta_2$) and from $E_1$ (if $\delta_2 \ne 0$): it has six parameters (seven with a known input), while the data determine only four (five) independent combinations, those fixed by $a, b, c, d$ (and $h$).

**Proposition 4.** From a measured concentration curve and input, one cannot decide whether the measurement is the total population $E$ with $\upsilon = u$ or only the labile (culturable) population $E_1$ with $\upsilon = \eta u$.

## Remarks

The source's claims beyond the statement above. Brouwer and coauthors count six parameters in the full model (seven with a known input) against four (five) combinations that the data identify, so that knowing two parameters independently can make the model identifiable, but only for suitable pairs: both decay rates $\theta_1, \theta_2$ suffice, while $\delta_1$ and $\rho$ do not (the take-away after Proposition 3). In Example 1, the three mechanisms produce identical fits to the unforced data, so those fits do not distinguish the mechanisms. Corollary 1 gives formulas for the submodel parameters in terms of the apparent parameters. Once the apparent parameters have been identified as in Proposition 2, the formulas recover the population-heterogeneity and hardening-off parameters for $\theta_1>\theta_2$ with known $u(t)$, and the viable-but-not-culturable parameters with known $\eta u(t)$. Their Examples 3 and 4 show how treating biphasic decay as monophasic can bias a risk assessment and a hydrological fate-and-transport model.

## Expansion

The system is linear with a $2 \times 2$ constant matrix $M$, so every coordinate and every sum of coordinates is a combination of $e^{-at}$ and $e^{-bt}$, plus the convolution of the input with the impulse response; normalizing the impulse response to $1$ at $t = 0$ defines $h$, and $Y'(0)/Y(0)$ gives the stated weighted rates. Sums of distinct exponentials with nonzero coefficients have identifiable exponents and coefficients, which yields the first half of Proposition 2 from the unforced curve when $c \notin \{0,1\}$; with $a, b, c, d$ known, the free response of the forced curve is known, and $h$ follows from the convolution term $\int_0^t e^{-b(t-s)}\upsilon(s)\,ds + h\int_0^t\big(e^{-a(t-s)} - e^{-b(t-s)}\big)\upsilon(s)\,ds$, since $\int_0^t\big(e^{-a(t-s)} - e^{-b(t-s)}\big)\upsilon(s)\,ds$ is not identically zero for $\upsilon \not\equiv 0$. For population heterogeneity with total concentration $E$ observed and $\theta_1>\theta_2$, the apparent parameters are $a=\theta_1$, $b=\theta_2$, $c=\rho$, $d=\omega$ and $h=\eta$.

## Sources

- A. F. Brouwer, M. C. Eisenberg, J. V. Remais, P. A. Collender, R. Meza and J. N. Eisenberg, "Modeling biphasic environmental decay of pathogens and implications for risk analysis", Environmental Science & Technology (2017), Eqs. (4)–(9), Propositions 1–4, the take-away after Proposition 3, Corollary 1, and Examples 1, 3 and 4, <https://doi.org/10.1021/acs.est.6b04030>, PMCID PMC5789392.
