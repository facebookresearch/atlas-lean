# Redundancy of birth and death rates for fractional dynamics of SIR-type models

**Projection formula.** Let $\dot Y = V(Y)$ be a compartment model on $Y \in \mathbb{R}^n_{\ge0} \setminus \{0\}$ with constant per-capita demographic rates, i.e. the total $N = \sum_i Y_i$ satisfies $\dot N = \sum_i \nu_i Y_i$ ($\nu_i$ = birth minus death rate of compartment $i$). With $Q_{ijk} = \frac12[\delta_{ij}(\nu_k - \nu_j) + \delta_{ik}(\nu_j - \nu_k)]$ and $Q_i(Y) = \sum_{j,k}Q_{ijk}Y_jY_k$,

$$\frac{\dot N}{N}Y_i = \nu_iY_i + \frac1N Q_i(Y),$$

so the fractions $y = Y/N$ obey $\dot y_i = F_i(Y)/N$ with $F_i(Y) = V_i(Y) - \nu_iY_i - Q_i(Y)/N$, the projection of $V$ onto the leaves of constant population. If moreover $V$ is homogeneous of degree one, $V(\lambda Y) = \lambda V(Y)$ for $\lambda > 0$ (the source's standing hypothesis in its Section 2; standard incidence satisfies it), then $F$ is homogeneous of degree one as well and $\dot y_i = F_i(y)$. Without homogeneity this last form fails: with no births or deaths and mass-action incidence, $V = (-\beta Y_1Y_2,\ \beta Y_1Y_2)$, one has $F = V$ and $N \equiv N_0$, so $\dot y_1 = -\beta N_0y_1y_2 \ne F_1(y) = -\beta y_1y_2$ whenever $\beta \ne 0$, $N_0 \ne 1$ and $y_1y_2 \ne 0$.

**Master model.** Two susceptible classes $\mathbb{S}_1, \mathbb{S}_2$ and infected $\mathbb{I}$: births $B = \delta_1\mathbb{S}_1 + \delta_2\mathbb{S}_2 + (1 - p_I)\delta_I\mathbb{I}$ enter $\mathbb{S}_i$ in proportions $q_i$ (a fraction $p_I$ of births to infected are infected), deaths at rates $\mu_1, \mu_2, \mu_I$, switching $\mathbb{S}_1 \leftrightarrow \mathbb{S}_2$ at rates $\alpha_1, \alpha_2$, standard incidence $\beta_i\mathbb{S}_i\mathbb{I}/N$, recovery from $\mathbb{I}$ into $\mathbb{S}_i$ at rates $\gamma_i$. Let $\nu_i = \delta_i - \mu_i$, $\nu_I = \delta_I - \mu_I$.

**Theorem.** If $\nu_1 = \nu_2 =: \nu$, the fractions $S_i = \mathbb{S}_i/N$, $I = \mathbb{I}/N$ satisfy the demography-free system

$$\dot S_1 = -\tilde\alpha_1S_1 + \tilde\alpha_2S_2 + \tilde\gamma_1I - \tilde\beta_1S_1I, \quad \dot S_2 = \tilde\alpha_1S_1 - \tilde\alpha_2S_2 + \tilde\gamma_2I - \tilde\beta_2S_2I, \quad \dot I = (\tilde\beta_1S_1 + \tilde\beta_2S_2)I - (\tilde\gamma_1 + \tilde\gamma_2)I,$$

with shifted parameters

$$\tilde\alpha_1 = \alpha_1 + q_2\delta_1,\ \ \tilde\alpha_2 = \alpha_2 + q_1\delta_2,\ \ \tilde\gamma_i = \gamma_i + q_i(1 - p_I)\delta_I,\ \ \tilde\beta_i = \beta_i + \nu_I - \nu.$$

All birth and death rates are thus absorbed into the remaining parameters, and two models with the same shifted parameters have isomorphic fractional dynamics. With $\Delta\nu_I = \nu - \nu_I$ (excess mortality of infecteds) and $\tilde\beta_1 > \tilde\beta_2$: if $\Delta\nu_I < \beta_2$ the variable-population model is isomorphic to a constant-population model with transmission coefficients $\beta_i - \Delta\nu_I > 0$; if $\Delta\nu_I > \beta_2$ it is isomorphic to a variable-population SI(R)S model with two recovery flows $\mathbb I \to \mathbb S_1$ and $\mathbb I \to \mathbb S_2$ and parameters $\beta'_2 = 0$, $\beta'_1 = \beta_1 - \beta_2$ and $\Delta\nu'_I = \Delta\nu_I - \beta_2$; if $\Delta\nu_I = \beta_2$ it is isomorphic to such an SI(R)S model with constant population.

## Remarks

**The source's claims beyond the statement above.** In arXiv:2302.04223v4, Sect. 3, the source writes of its master model: "All parameters are assumed nonnegative. Also $p_{I}\leq 1$, $q_{1}+q_{2}=1$, $\beta_{1}+\beta_{2}>0$ and $\gamma_{1}+\gamma_{2}>0$."

In arXiv:2302.04223v4, Sect. 4, Corollary 4.1 reads: "Consider the dynamics of fractional variables in the models of Table 4, for BuDr and AABH under the restriction $\mu_{1}=\mu_{2}$. Disregarding boundary configurations $\tilde{\gamma}_{i}=0$ in parameter space ${\mathcal{A}}$, the following relations hold. i) The model of AABH [1] is isomorphic to the master model (3.8) and covers all other models. ii) The SIS-type model of LiMa [10] with time dependent population size coincides with the subcase $\min\{\beta_{1},\beta_{2}\}<\Delta\mu_{I}$ of AABH [1]. iii) The constant population model of KZVH [9] coincides with the subcase $\min\{\beta_{1},\beta_{2}\}>\Delta\mu_{I}$ of AABH [1]. iv) The subcase $\min\{\beta_{1},\beta_{2}\}=\Delta\mu_{I}$ of AABH [1] reduces to the SI(R)S model (4.1). v) The models of HaCa [4] and KZVH [9] are isomorphic." (its list items set inline)

## Proof sketch

Since $\frac{d}{dt}(Y_i/N) = (V_i - Y_i\dot N/N)/N$ and $\dot N/N$ is linear in $Y/N$, demographic terms become linear (births redistribute fractions) or quadratic with coefficients $\nu_j - \nu_k$ (differential growth of compartments). When all susceptible classes grow at the same per-capita rate, the only surviving quadratic term is $(\nu_I - \nu)S_iI$, which has the same form as standard incidence and shifts $\beta_i$; the linear birth flows simply add to switching and recovery rates. A negative $\tilde\beta_2$ is realized by $\beta'_2 = 0$ and the excess mortality $\Delta\nu'_I = -\tilde\beta_2 > 0$, which accounts for the case distinction in the theorem.

## Sources

- Florian Nill, "On the Redundancy of Birth and Death Rates in Homogeneous Epidemic SIR Models", *Fractal and Fractional* 7 (2023), 313, <https://doi.org/10.3390/fractalfract7040313>. Preprint version: arXiv:2302.04223 (2023), Section 2 (constant per-capita demographic rates and the projection lemma), Section 3 (three-compartment master model and its proposition), Section 4 (isomorphisms between models from the literature), <https://doi.org/10.48550/arXiv.2302.04223>.
