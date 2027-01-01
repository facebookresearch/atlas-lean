# FLLN for varying infectivity and waning immunity

This page is about the large-population limit of an individual-based epidemic model. After each infection, an individual's infectivity and its gradual recovery of susceptibility are random functions of the time since that infection. It asks how the average susceptibility and the average force of infection behave as the population size $N$ tends to infinity.

**Model.** In a population of $N$ individuals, each infection of an individual draws a random infectivity function $\lambda(t)$ and susceptibility function $\gamma(t)$ of the time $t$ since that infection, the pairs $(\lambda, \gamma)$ drawn at different infections being i.i.d.: the individual is infectious with intensity $\lambda(t)$ during its infectious period $[0, \eta)$, where $\eta = \sup\{t \ge 0 : \lambda(t) > 0\}$, has zero susceptibility while infected, and then regains susceptibility gradually. Throughout (Assumption 2.1(i) of the source), $0 \le \gamma_0(t), \gamma(t) \le 1$ almost surely and there is a deterministic constant $\lambda_* < \infty$ with $0 \le \lambda_0(t), \lambda(t) \le \lambda_*$ almost surely for all $t \ge 0$, where $(\lambda_0, \gamma_0)$ are the infectivity and susceptibility functions of an individual of the initial population, valid until its first infection after time $0$, drawn i.i.d. over individuals and independently of the pairs $(\lambda, \gamma)$; $\eta_0 = \sup\{t \ge 0 : \lambda_0(t) > 0\}$ is its remaining infectious period ($\eta_0 = 0$ for an initially susceptible individual), $\bar I(0) = \mathbb P(\eta_0 > 0)$ is the initially infected fraction, and $\bar\lambda_0(t) = \mathbb E[\lambda_0(t) \mid \eta_0 > 0]$. Infections occur at rate (susceptibility of the target) $\times$ (average force of infection). Let $\overline{\mathfrak S}^N(t)$ be the average susceptibility and $\overline{\mathfrak F}^N(t)$ the average force of infection, that is, the averages over the $N$ individuals of their current susceptibility and their current infectivity at time $t$, and let $\bar\lambda(t) = \mathbb E[\lambda(t)]$. In the equations below, $\mathbb E$ is the expectation over the random functions $\gamma_0$ and $\gamma$. Write $D^2$ for the space of pairs of càdlàg functions on $[0, \infty)$, with the Skorokhod topology; the convergence below is as $N \to \infty$.

**Theorem.** $(\overline{\mathfrak S}^N, \overline{\mathfrak F}^N) \to (x, y)$ in probability in $D^2$, where $(x, y)$ is the unique solution of

$$\begin{aligned}
x(t) &= \mathbb E\Bigl[\gamma_0(t)e^{-\int_0^t\gamma_0(r)y(r)dr}\Bigr] + \int_0^t \mathbb E\Bigl[\gamma(t-s)e^{-\int_s^t \gamma(r-s)y(r)dr}\Bigr]x(s)y(s)\,ds,\\
y(t) &= \bar I(0)\bar\lambda_0(t) + \int_0^t \bar\lambda(t-s)x(s)y(s)\,ds,
\end{aligned}$$

with $\bar I(0)$ and $\bar\lambda_0$ as defined above.

## Remarks

The source's claims beyond the statement above. With $\gamma = \mathbf 1_{t \ge \zeta}$, where $\zeta$ is the random time after infection at which full susceptibility returns, the model reduces to a non-Markovian SIRS model, and with exponential periods to the classical SIRS ODE (Section 3).

## Sources

- Raphaël Forien, Guodong Pang, Étienne Pardoux and Arsene Brice Zotsa-Ngoufack, "Stochastic epidemic models with varying infectivity and waning immunity", The Annals of Applied Probability 35 (2025), 2175–2216, <https://doi.org/10.1214/25-aap2170>; numbering as in arXiv:2210.04667: Section 2 (model), Assumption 2.1, Theorems 3.1 and 3.2, Section 3 (reduction to SIS and SIRS).
