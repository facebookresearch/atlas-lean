# Random initial data do not amplify early growth

This page asks whether uncertainty in the initial number of infected, with a deterministic contact rate, amplifies the expected number of infected in the initial exponential phase of the SIR model beyond the mean model, as uncertainty in the contact rate does.

**Setting.** In the SIR model $S' = -\beta S I$, $I' = \beta S I - \gamma I$, the contact rate $\beta$, the recovery rate $\gamma$ and $S(0) = S_0$ are deterministic, and the initial fraction of infectious individuals is random, $I(z, 0) = I_0 + \mu z$ with $\mu > 0$ and $z$ a real random variable with density $p(z)$. Here $S$ and $I$ are the fractions of susceptible and infectious individuals, and $\mathbb{E}$ is the expectation with respect to $z$, $\mathbb{E}[f(z)] = \int_{\mathbb{R}} f(z)\, p(z)\, dz$. During the initial exponential phase $S \approx S_0$, so

$$I(z, t) = (I_0 + \mu z)\, e^{(\beta S_0 - \gamma)t}.$$

**Proposition.** Uncertainty in the initial data alone, $I(z, 0) = I_0 + \mu z$ with $\beta$ deterministic, has no such effect: $\mathbb{E}[I(\cdot, t)] = (I_0 + \mu\bar z) e^{(\beta S_0 - \gamma)t}$ with $\bar z = \mathbb{E}[z]$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

- [Solution of the Kermack–McKendrick SIR system](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Expansion

The solution in the exponential phase is linear in $z$, so only the mean enters.

## Sources

- G. Albi, L. Pareschi, M. Zanella, "Control with uncertain data of socially structured compartmental epidemic models", *Journal of Mathematical Biology* 82 (2021) 63, section "Socially structured models with uncertain inputs", Eq. (20). <https://doi.org/10.1007/s00285-021-01617-y> (PMC8141280).
