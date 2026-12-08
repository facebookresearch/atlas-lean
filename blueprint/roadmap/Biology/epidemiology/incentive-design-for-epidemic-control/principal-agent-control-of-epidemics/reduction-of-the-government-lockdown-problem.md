# Reduction of the government lockdown problem

This page concerns the government's side of a principal-agent model of epidemic control in a stochastic SIS/SIR model. It asks how the government's choice of a testing policy and a tax, under the population's best response and participation constraint, can be recast as a control problem that dynamic programming can solve.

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

**Stackelberg game.** Given $(\alpha, \chi)$, the population (agent) solves

$$
V^{\mathrm A}_0(\alpha, \chi) = \sup_\beta \mathbb{E}^{\mathbb P^{\alpha,\beta}}\Big[\int_0^T u(t, \beta_t, I_t)\,\mathrm{d}t + U(-\chi)\Big],
$$

where $u : [0,T] \times B \times \mathbb R_+ \to \mathbb R$ is continuous, rewards social interaction up to a natural level $\bar\beta \le \beta^{\max}$ and penalizes infection, and $U$ is a continuous increasing bijection of $\mathbb R$ with $U(0) = 0$, with inverse $U^{-1}$. The government (principal) maximizes $\mathbb{E}\big[\chi - \int_0^T (c(I_t) + k(t, \alpha_t, S_t, I_t))\,\mathrm{d}t\big]$ over policies with $V^{\mathrm A}_0 \ge \underline v$ (participation constraint, with $\underline v \in \mathbb R$ the population's reservation utility), anticipating the agent's best response. Here $c$ is the government's cost of the infected proportion and $k(t, a, s, i)$ is its cost of the testing level $a$ at time $t$ in state $(s, i)$. The government's optimal value is $V^{\mathrm P}_0$.

**Admissible testing policies.** A testing policy $\alpha$ is admissible if it is $A$-valued, the reference dynamics under $\alpha$ have a unique weak solution $\mathbb P^\alpha$, and $(S, I)$ is $\mathbb R_+^2$-valued $\mathbb P^\alpha$-a.s. Admissible taxes $\chi$ are real-valued $\mathcal F_T$-measurable random variables with $\mathbb E^{\mathbb P^{\alpha'}}\big[|U(-\chi)|^p\big] < \infty$ for some $p > 1$ and every admissible testing policy $\alpha'$.

**Assumption.** There is a unique Borel-measurable map $b^\star : [0,T] \times (0,\infty)^2 \times \mathbb{R} \times A \to B$ such that $b^\star(t, s, i, z, a) \in \operatorname{argmax}_{b \in B}\big(u(t, b, i) - b\sqrt{a}\, s i z\big)$ for all $(t, s, i, z, a) \in [0,T] \times (0,\infty)^2 \times \mathbb{R} \times A$.

**Notation.** $\mathbb F = (\mathcal F_t)_{t\in[0,T]}$ is the natural filtration of the canonical process $(S, I, \Lambda)$ on the source's canonical space, with $\Lambda$ the relaxed testing control (so $\mathcal F_T$ above is its terminal $\sigma$-algebra). For a probability measure $\mathbb P$, $\mathbb F^{\mathbb P}$ is the $\mathbb P$-augmentation of $\mathbb F$, $\mathcal F^{\mathbb P}_t = \mathcal F_t \vee \sigma(\mathcal N^{\mathbb P})$ with $\mathcal N^{\mathbb P}$ the $\mathbb P$-null sets. The process $\widehat\sigma$ is the pathwise density of the quadratic variation of $S$, $\widehat\sigma_t^2 := \limsup_{n\to\infty} n\big(\langle S\rangle_t - \langle S\rangle_{t-1/n}\big)$, so that $\widehat\sigma_t = \sigma S_t I_t \alpha_t$, $\mathrm d\mathbb P^\alpha \otimes \mathrm dt$-a.e. With $p$ as above, $\mathbb H^p(\mathbb P^\alpha)$ is the set of $\mathbb F^{\mathbb P^\alpha}$-predictable real-valued processes $Z$ with

$$
\|Z\|^p_{\mathbb H^p(\mathbb P^\alpha)} := \mathbb E^{\mathbb P^\alpha}\Big[\Big(\int_0^T \big|\widehat\sigma_s Z_s\big|^2\,\mathrm ds\Big)^{p/2}\Big] < \infty .
$$

**Continuation utility.** For an admissible testing policy $\alpha$ and $Z \in \mathbb H^p(\mathbb P^\alpha)$, put $\beta^\star_t = b^\star(t, S_t, I_t, Z_t, \alpha_t)$ and

$$
Y^{\underline v, Z}_t := \underline v - \int_0^t \Big(Z_s(\mu + \nu + \gamma + \rho) I_s + u(s, \beta^\star_s, I_s) - \beta^\star_s\sqrt{\alpha_s}\, S_s I_s Z_s\Big)\,\mathrm{d}s - \int_0^t Z_s\,\mathrm{d}I_s ,\quad t \in [0,T],
$$

the representation of admissible taxes started at $\underline v$. $\mathbb P^{\star,\alpha,Z}$ is the law of the dynamics under $\alpha$ and the optimal response $\beta^\star = b^\star(\cdot, S, I, Z, \alpha)$, that is, $\mathbb P^{\alpha,\beta^\star}$.

**Theorem.** Under the assumption above, the government's problem becomes a standard stochastic control problem over $(\alpha, Z)$ with state $(S, I, Y)$:

$$
V^{\mathrm P}_0 = \sup_{(\alpha, Z)} \mathbb{E}^{\mathbb P^{\star,\alpha,Z}}\Big[-U^{-1}\big(Y^{\underline v, Z}_T\big) - \int_0^T \big(c(I_s) + k(s, \alpha_s, S_s, I_s)\big)\,\mathrm{d}s\Big],
$$

where the supremum is over admissible testing policies $\alpha$ and $Z \in \mathbb{H}^p(\mathbb P^\alpha)$, and $Y^{\underline v, Z}$ is the continuation utility defined above.

## Expansion

Once taxes are parametrized by $(Y_0, Z)$, incentive compatibility holds automatically, and the participation constraint binds at $Y_0 = \underline v$; the government's problem is then solved by its HJB equation, numerically in the paper.

## Sources

- Emma Hubert, Thibaut Mastrolia, Dylan Possamaï and Xavier Warin, "Incentives, lockdown, and testing: from Thucydides's analysis to the COVID-19 pandemic", arXiv (2020), Section 4, Lemma 4.9, <https://doi.org/10.48550/arXiv.2009.00484>.
- J. Cvitanić, D. Possamaï and N. Touzi, "Dynamic programming approach to principal-agent problems", Finance and Stochastics 22 (2018), 1–37, Section 3, Theorem 3.6, <https://doi.org/10.1007/s00780-017-0344-4>.
