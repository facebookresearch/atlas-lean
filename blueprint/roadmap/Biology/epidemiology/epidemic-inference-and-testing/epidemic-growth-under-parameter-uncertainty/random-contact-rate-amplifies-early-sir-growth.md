# Random contact rate amplifies early SIR growth

This page asks how uncertainty in the contact rate of the SIR model changes the expected number of infected during the initial exponential phase, compared with the model that uses the mean contact rate.

**Setting.** In the SIR model $S' = -\beta(z) S I$, $I' = \beta(z) S I - \gamma I$, let the contact rate be random, $\beta(z) = \beta + \alpha z$ with $\alpha > 0$ and $z$ a real random variable with density $p(z)$, while $S(0) = S_0$, $I(0) = I_0$ and $\gamma$ are deterministic. Here $S$ and $I$ are the fractions of susceptible and infectious individuals, $\gamma$ is the recovery rate, $\mathbb{E}$ is the expectation with respect to $z$, $\mathbb{E}[f(z)] = \int_{\mathbb{R}} f(z)\, p(z)\, dz$, and $\sinh$ is the hyperbolic sine. During the initial exponential phase $S \approx S_0$, so

$$I(z, t) = I_0\, e^{((\beta + \alpha z) S_0 - \gamma)\, t}.$$

**Proposition.** The expected prevalence is the deterministic exponential corrected by the moment generating function of $z$: $\mathbb{E}[I(\cdot, t)] = I_0\, e^{(\beta S_0 - \gamma)t}\, W(t)$ with $W(t) = \mathbb{E}\big[e^{\alpha z S_0 t}\big]$. If $S_0 > 0$, $\mathbb{E}[z] = 0$ and $z$ is not almost surely constant, then $W(t) > 1$ for all $t > 0$: uncertainty in the contact rate amplifies expected early growth beyond that of the mean model. For $z$ uniform on $[-1, 1]$, $W(t) = \sinh(\alpha S_0 t)/(\alpha S_0 t)$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Proof depends on

- [Solution of the Kermack–McKendrick SIR system](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Expansion

The factorization is linearity of expectation applied to the explicit exponential. For the amplification, $x \mapsto e^{\alpha S_0 t x}$ is strictly convex, so Jensen's inequality gives $W(t) > e^{\alpha S_0 t\, \mathbb{E}[z]} = 1$; the uniform case is $\frac12\int_{-1}^{1} e^{c z}\, dz = \sinh(c)/c$ with $c = \alpha S_0 t$.

## Sources

- G. Albi, L. Pareschi, M. Zanella, "Control with uncertain data of socially structured compartmental epidemic models", *Journal of Mathematical Biology* 82 (2021) 63, section "Socially structured models with uncertain inputs", Eq. (19) and the paragraph after it (the amplification observation is attributed there to Roberts 2013). <https://doi.org/10.1007/s00285-021-01617-y> (PMC8141280).
