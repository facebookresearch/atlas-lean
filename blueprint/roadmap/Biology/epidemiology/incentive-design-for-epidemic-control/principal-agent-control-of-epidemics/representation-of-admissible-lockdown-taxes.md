# Representation of admissible lockdown taxes

This page concerns a principal-agent model of epidemic control: a government sets a testing policy and a terminal tax, and the population chooses an unobserved contact rate in a stochastic SIS/SIR model. It asks what form every admissible tax takes, and what the population's best response and value are.

**Epidemic dynamics.** On $[0,T]$ the susceptible and infected fractions follow the controlled stochastic SIS/SIR model

$$
\begin{aligned}
\mathrm{d}S_t &= \big(\lambda - \mu S_t + \nu I_t - \beta_t\sqrt{\alpha_t}\, S_t I_t\big)\,\mathrm{d}t + \sigma\alpha_t S_t I_t\,\mathrm{d}W_t,\\
\mathrm{d}I_t &= \big(\beta_t\sqrt{\alpha_t}\, S_t I_t - (\mu + \nu + \gamma + \rho) I_t\big)\,\mathrm{d}t - \sigma\alpha_t S_t I_t\,\mathrm{d}W_t,
\end{aligned}
$$

with birth rate $\lambda$, natural death rate $\mu$, disease death rate $\gamma$, recovery-with-immunity rate $\rho$ ($\rho = 0$: SIS) and recovery-without-immunity rate $\nu$ ($\nu = 0$: SIR), noise intensity $\sigma > 0$, a Brownian motion $W$ and known initial values $(S_0, I_0) = (s_0, i_0)$. The population chooses its contact (transmission) rate $\beta_t \in B := [0, \beta^{\max}]$, for a fixed constant $\beta^{\max} > 0$ (the maximum rate of interaction considered), which the government cannot observe (moral hazard). The government chooses a testing policy $\alpha_t \in A := [\varepsilon, 1]$, for a fixed small $\varepsilon \in (0,1)$, where smaller $\alpha$ means more testing and isolation of positives, and a terminal tax $\chi$ that may depend on the observed paths of $(S, I)$.

**Reference dynamics.** For a testing policy $\alpha$, the dynamics without the contact term are

$$
\begin{aligned}
\mathrm{d}S_t &= \big(\lambda - \mu S_t + \nu I_t\big)\,\mathrm{d}t + \sigma\alpha_t S_t I_t\,\mathrm{d}W_t,\\
\mathrm{d}I_t &= -(\mu + \nu + \gamma + \rho) I_t\,\mathrm{d}t - \sigma\alpha_t S_t I_t\,\mathrm{d}W_t .
\end{aligned}
$$

A contact rate is an $\mathbb F$-predictable $B$-valued process $\beta$. Given $\alpha$, $\mathbb P^{\alpha,\beta}$ is the probability measure, equivalent to $\mathbb P^\alpha$ (defined below), under which $(S, I)$ follows the controlled model above.

**Population's problem.** Given $(\alpha, \chi)$, the population (agent) solves

$$
V^{\mathrm A}_0(\alpha, \chi) = \sup_\beta \mathbb{E}^{\mathbb P^{\alpha,\beta}}\Big[\int_0^T u(t, \beta_t, I_t)\,\mathrm{d}t + U(-\chi)\Big],
$$

where $u : [0,T] \times B \times \mathbb R_+ \to \mathbb R$ is continuous, rewards social interaction up to a natural level $\bar\beta \le \beta^{\max}$ and penalizes infection, and $U$ is a continuous increasing bijection of $\mathbb R$ with $U(0) = 0$. A contact rate that attains the supremum is an optimal response. The government guarantees the population at least a reservation utility $\underline v \in \mathbb R$ (participation constraint $V^{\mathrm A}_0 \ge \underline v$).

**Admissible policies.** A testing policy $\alpha$ is admissible if it is $A$-valued, the reference dynamics under $\alpha$ have a unique weak solution $\mathbb P^\alpha$, and $(S, I)$ is $\mathbb R_+^2$-valued $\mathbb P^\alpha$-a.s. A policy $(\alpha, \chi)$ is admissible if $\alpha$ is an admissible testing policy, $\chi$ is a real-valued $\mathcal F_T$-measurable random variable, there is $p > 1$ with $\mathbb E^{\mathbb P^{\alpha'}}\big[|U(-\chi)|^p\big] < \infty$ for every admissible testing policy $\alpha'$ (condition (4.8)), and $V^{\mathrm A}_0(\alpha, \chi) \ge \underline v$.

**Assumption.** There is a unique Borel-measurable map $b^\star : [0,T] \times (0,\infty)^2 \times \mathbb{R} \times A \to B$ such that $b^\star(t, s, i, z, a) \in \operatorname{argmax}_{b \in B}\big(u(t, b, i) - b\sqrt{a}\, s i z\big)$ for all $(t, s, i, z, a) \in [0,T] \times (0,\infty)^2 \times \mathbb{R} \times A$.

**Notation.** $\mathbb F = (\mathcal F_t)_{t\in[0,T]}$ is the natural filtration of the canonical process $(S, I, \Lambda)$ on the source's canonical space, with $\Lambda$ the relaxed testing control (so $\mathcal F_T$ above is its terminal $\sigma$-algebra). For a probability measure $\mathbb P$, $\mathbb F^{\mathbb P} = (\mathcal F^{\mathbb P}_t)_{t\in[0,T]}$ is the $\mathbb P$-augmentation of $\mathbb F$, $\mathcal F^{\mathbb P}_t = \mathcal F_t \vee \sigma(\mathcal N^{\mathbb P})$ with $\mathcal N^{\mathbb P}$ the $\mathbb P$-null sets, and $\mathbb F^{\mathbb P+} = (\mathcal F^{\mathbb P+}_t)_{t\in[0,T]}$ is its right limit. The process $\widehat\sigma$ is the pathwise density of the quadratic variation of $S$, $\widehat\sigma_t^2 := \limsup_{n\to\infty} n\big(\langle S\rangle_t - \langle S\rangle_{t-1/n}\big)$, so that $\widehat\sigma_t = \sigma S_t I_t \alpha_t$, $\mathrm d\mathbb P^\alpha \otimes \mathrm dt$-a.e. For $p$ as in (4.8), $\mathbb H^p(\mathbb P^\alpha)$ is the set of $\mathbb F^{\mathbb P^\alpha}$-predictable real-valued processes $Z$ with

$$
\|Z\|^p_{\mathbb H^p(\mathbb P^\alpha)} := \mathbb E^{\mathbb P^\alpha}\Big[\Big(\int_0^T \big|\widehat\sigma_s Z_s\big|^2\,\mathrm ds\Big)^{p/2}\Big] < \infty .
$$

**Theorem.** Under this assumption, for each admissible policy $(\alpha, \chi)$ there exist a unique $\mathcal F_0^{\mathbb P^\alpha+}$-measurable $Y_0$ and a unique $Z \in \mathbb{H}^p(\mathbb P^\alpha)$, with $p$ as in (4.8), such that, $\mathbb P^\alpha$-a.s.,

$$
U(-\chi) = Y_0 - \int_0^T \Big(Z_t(\mu + \nu + \gamma + \rho) I_t + u(t, \beta^\star_t, I_t) - \beta^\star_t\sqrt{\alpha_t}\, S_t I_t Z_t\Big)\,\mathrm{d}t - \int_0^T Z_t\,\mathrm{d}I_t ,
$$

where $\beta^\star_t = b^\star(t, S_t, I_t, Z_t, \alpha_t)$ with $b^\star$ the map of the assumption. Moreover $\beta^\star$ is the unique optimal response of the population and $V^{\mathrm A}_0(\alpha, \chi) = \mathbb{E}^{\mathbb P^\alpha}[Y_0]$.

## Expansion

The representation is a backward stochastic differential equation for the agent's continuation utility $Y_t$, driven by the observable infected process. Because $S$ and $I$ are driven by the same Brownian motion with opposite signs, the volatility matrix is degenerate, and the standard condition of continuous-time contract theory (drift proportional to volatility) fails. The proof therefore works with weak formulations on the canonical space and relaxed controls, and uses a martingale representation along $I$. The sensitivity $Z_t$ is the marginal tax per unit of observed infections. The agent's Hamiltonian $u(t, b, I) - b\sqrt{\alpha}\, S I Z$ shows how a larger $Z$ makes contacts costlier and induces voluntary lockdown. Indexing the tax on $S$ instead of $I$ gives an equivalent representation.

## Sources

- Emma Hubert, Thibaut Mastrolia, Dylan Possamaï and Xavier Warin, "Incentives, lockdown, and testing: from Thucydides's analysis to the COVID-19 pandemic", arXiv (2020), Section 4, Theorem 4.7, <https://doi.org/10.48550/arXiv.2009.00484>.
