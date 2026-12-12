# Endemic threshold of a reinfection model with waning immunity and recurrent vaccination

**Model.** In a closed population, each individual alternates between an infectious state $I$ and a (partially) susceptible state $S$. On infection it draws a random infectiousness curve $\lambda \ge 0$ with a random infectious period $T_I \ge 0$, with $\lambda(a) = 0$ for $a \ge T_I$; on recovery, and again at each vaccination, it draws an independent random susceptibility curve $\sigma$ of the time since that event, with values in $[0,1]$ and non-decreasing on $[0,\infty)$. Susceptible individuals are re-vaccinated according to a renewal process with inter-dose times distributed as $T_V$, independent of $\sigma$, until reinfected. The standing hypotheses are that the three laws are probability measures, that $(\lambda, a) \mapsto \lambda(a)$ and $(\sigma, a) \mapsto \sigma(a)$ are jointly measurable, that $T_I$ and $T_V$ are integrable, take values in $[0,\infty)$ and have laws without atoms, and that the basic reproduction number

$$
R_0 = \int_0^\infty \mathbb{E}[\lambda(a)]\,da
$$

is finite, $\lambda(a)$ being integrable for the product of its law and Lebesgue measure on $(0,\infty)$. With $\varphi(a) = \int_0^a \sigma(u)\,du$, the stationary mean susceptibility is

$$
\Sigma = \frac{\mathbb{E}\bigl[\int_0^{T_V}\sigma(a)\,da\bigr]}{\mathbb{E}[T_V]} = \frac{\mathbb{E}[\varphi(T_V)]}{\mathbb{E}[T_V]},
$$

with $\Sigma = 0$ when $\mathbb{E}[T_V] = 0$.

**Equilibria.** An *equilibrium* is a pair of age profiles $I, S$ on $[0,\infty)$ with $I(0), S(0) \ge 0$, both integrable on $(0,\infty)$ with $\int_0^\infty I + \int_0^\infty S = 1$, such that, for the force of infection $\Lambda = \int_0^\infty \mathbb{E}[\lambda(a) \mid T_I > a]\,I(a)\,da$ and the mean susceptibility $\mathbb{E}_a[\sigma(a)] = \mathbb{E}[\sigma(a)e^{-\Lambda\varphi(a)}]/\mathbb{E}[e^{-\Lambda\varphi(a)}]$ of a susceptible individual of age $a$,

- $I(a) = I(0)\,\mathbb{P}(T_I > a)$ and $S(a) = S(0)\,\mathbb{P}(T_V > a)\exp\bigl(-\Lambda\int_0^a \mathbb{E}_u[\sigma(u)]\,du\bigr)$ for every $a \ge 0$,
- $I(0) = \Lambda\int_0^\infty \mathbb{E}_a[\sigma(a)]\,S(a)\,da$ and $S(0) = \int_0^\infty \mu_I I + \int_0^\infty \mu_V S$.

Here $\mathbb{E}[\lambda(a) \mid T_I > a] = \mathbb{E}[\lambda(a)\mathbf 1_{\{T_I > a\}}]/\mathbb{P}(T_I > a)$, and $\int_0^\infty \mu f = \int f(a)/\rho([a,\infty))\,\rho(da)$ for the hazard rate $\mu$ of a law $\rho$, here the laws of $T_I$ and $T_V$; a quotient with denominator $0$ is read as $0$. These are the stationary solutions of the source's limiting PDE system, with the survival functions in place of $e^{-\int_0^a\mu_I}$ and $e^{-\int_0^a\mu_V}$. An equilibrium is *endemic* if $I(0) > 0$.

**Statement.** Suppose that the susceptibility curves are *comonotone*: for any two curves $\sigma, \sigma'$ and ages $a, b \ge 0$, $\varphi'(b) < \varphi(a)$ implies $\sigma'(b) \le \sigma(a)$, where $\varphi'(b) = \int_0^b \sigma'$. This holds when all curves agree on $[0,\infty)$ ([deterministic susceptibility](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/comonotone-of-deterministic.md)) and when every curve is of SIRS type, $\sigma(a) = \mathbf 1_{\{a \ge T_R\}}$ on $[0,\infty)$ for some $T_R$ ([SIRS-type susceptibility](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/comonotone-of-sirs.md)). Then an endemic equilibrium exists if and only if $R_0\Sigma > 1$.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- The unique disease-free equilibrium is $S(a) = \mathbb{P}(T_V > a)/\mathbb{E}[T_V]$, the stationary age law of the vaccination renewal process ([the disease-free equilibrium](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/is-equilibrium-and-disease-free-iff.md)).
- Endemic equilibria correspond to the positive roots $x = R_0 I(0)$ of $F_e(x) = R_0$, where $F_e(x) = x\,\mathbb{E}[T_I] + x\,\mathbb{E}\bigl[\int_0^{T_V} e^{-x\varphi(a)}\,da\bigr]/\mathbb{E}\bigl[1 - e^{-x\varphi(T_V)}\bigr]$ ([endemic equilibria give roots](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/endemic-function-eq.md), [roots give endemic equilibria](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/is-endemic-equilibrium-endemic.md)).
- $\Sigma$ is the mean susceptibility at the disease-free equilibrium ([its integral form](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/stationary-susc-eq-integral-dfe.md)), $F_e(x) \to 1/\Sigma$ as $x \downarrow 0$ ([the endemic threshold](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/tendsto-endemic-function.md)), and for arbitrary susceptibility curves an endemic equilibrium exists whenever $R_0\Sigma > 1$ ([existence above the threshold](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/exists-is-endemic-equilibrium.md)).
- For comonotone curves $F_e$ is strictly increasing on $(0,\infty)$ ([the endemic function is increasing](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/strict-mono-on-endemic-function.md)) and the endemic equilibrium is unique ([uniqueness](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/eq-on-of-comonotone.md)).
- With $\Phi(t) = \int_0^t \mathbb{E}[\sigma(a)]\,da$, which is convex ([$\Phi$ is convex](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/convex-on-mean-cum-susc.md)), $\Sigma = \mathbb{E}[\Phi(T_V)]/\mathbb{E}[T_V]$ ([this formula](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/stationary-susc-eq-integral-mean-cum-sus.md)). For $\mathbb{E}[T_V] = m > 0$, $\Sigma \ge \Phi(m)/m$ ([evenly spaced doses are optimal](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/mean-cum-susc-div-le-stationary-susc.md)), with equality for $T_V \equiv m$ ([the evenly spaced schedule](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/stationary-susc-dirac.md)). $\Sigma$ is monotone for the convex order ([less dispersed schedules are better](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/stationary-susc-le-of-convex-order-le.md)), and replacing $T_V$ by $mT_V$ makes $\Sigma$ non-decreasing in $m > 0$ ([more doses lower $\Sigma$](../../../../sir-seir-and-sis-models/sir-model-with-leaky-vaccine-reinfection/monotone-on-stationary-susc-scale.md)).

The source also states the large-population limit of the individual-based model and the well-posedness of its PDE system. "Theorem 1 (Forien et al. (2022), Theorem 3.2). Suppose that there exists $\lambda_{\max}$ such that $\lambda(a) \le \lambda_{\max}$ almost surely for all $a \ge 0$. Then for any $t \ge 0$ we have $\lim_{N\to\infty} \nu^N_I(t) = I(t,a)\,da$, $\lim_{N\to\infty} \nu^N_S(t) = S(t,a)\,da$ in distribution for the topology of weak convergence." (Section 2.3.) "Proposition 1. Equation (5) has a unique weak solution on the Skorokhod space $\mathbb{D}(\mathbb{R}^+, \mathbb{R}^+)$, when the following conditions hold" (Section 2.4); the conditions are a uniform bound on $\mathbb{E}[\lambda(a)]$ and the boundedness of the densities of $T_I$ and $T_V$ and of the function (11) of the initial age profiles.

Foutel-Rodier, Charpentier and Guérin write that "the function $m \mapsto \mathbb{E}[\Phi(mT_V)]/\mathbb{E}[mT_V]$ is increasing" (Section 4.2), while they call the susceptibility curves "non-decreasing" (Section 2) and prove that $F_e$ "is increasing" from $F_e'(x) > 0$ (proof of Proposition 4). It is not increasing for every susceptibility law; see the Expansion.

## Expansion

Derived here, not stated in the source: $\Sigma$ of the law of $mT_V$ equals $\mathbb{E}[\Phi(mT_V)/m]/\mathbb{E}[T_V]$, and since $\Phi$ is convex with $\Phi(0) = 0$, $\Phi(mt)/m$ is non-decreasing in $m > 0$ for each $t \ge 0$, so $\Sigma$ is non-decreasing in $m$. It need not be increasing. In the source's SIS case, $\sigma \equiv 1$ (no immunity after infection or vaccination), $\Phi(t) = t$ and $\Sigma = 1$ for every $m$. In its SIRS case with $\sigma(a) = \mathbf 1_{\{a \ge 1\}}$ and $T_V$ uniform on $[0,1]$, $\Phi(t) = (t-1)_+$, so $\Sigma = \mathbb{E}[(mT_V - 1)_+]/(m/2) = 0$ for every $m \le 1$, and $\Sigma > 0$ for $m > 1$.

## Proof sketch

Stationary solutions satisfy $I' = -\mu_I I$ and $S' = -\mu_V S - \mathbb{E}_a[\sigma(a)]\Lambda S$, giving the stated profiles, and $\Lambda = I(0)R_0$. The boundary condition $I(0) = \Lambda\int_0^\infty \mathbb{E}_a[\sigma(a)]S(a)\,da$ yields $S(0) = I(0)/\mathbb{E}[1 - e^{-x\int_0^{T_V}\sigma}]$, and normalizing $\int I + \int S = 1$ is exactly $F_e(x) = R_0$. Writing $\phi(a) = \int_0^a\sigma$, $F_e(x) = x\,\mathbb{E}[T_I] + \mathbb{E}[\int_0^{T_V}e^{-x\phi}]/\mathbb{E}[\int_0^{T_V}\sigma e^{-x\phi}]$. In the SIRS case this equals $x\,\mathbb{E}[T_I] + 1 + \mathbb{E}[T_V \wedge T_R]/\mathbb{E}[\int_0^{(T_V - T_R)_+}e^{-xa}da]$, visibly increasing. In the deterministic case the derivative's numerator is a symmetrized double integral of $(\sigma(a)-\sigma(b))(\phi(a)-\phi(b))e^{-x(\phi(a)+\phi(b))} \ge 0$, since $\sigma$ and $\phi$ are both non-decreasing. The threshold has a branching interpretation: an infective in the disease-free population makes on average $R_0$ contacts, each hitting an individual whose susceptibility has mean $\Sigma$, so the initial branching process is supercritical iff $R_0\Sigma > 1$.

## Sources

- Félix Foutel-Rodier, Arthur Charpentier and Hélène Guérin, "Optimal vaccination policy to prevent endemicity: a stochastic model", *Journal of Mathematical Biology* 90 (2025), 10, <https://doi.org/10.1007/s00285-024-02171-z>. Preprint version: arXiv:2306.13633 (2023), Section 2 (model and Eq. for $R_0$), Section 3, Propositions 3 and 4, and Section 4.2 (optimal strategy for a fixed cost), <https://doi.org/10.48550/arXiv.2306.13633>.
