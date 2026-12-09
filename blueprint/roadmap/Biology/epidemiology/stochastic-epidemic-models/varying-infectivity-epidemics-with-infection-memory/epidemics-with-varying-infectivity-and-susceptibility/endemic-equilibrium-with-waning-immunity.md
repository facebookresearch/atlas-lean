# Endemic equilibrium with waning immunity

This page is about the deterministic large-population limit of an epidemic model with varying infectivity and gradually waning immunity. It asks what long-time limits the average susceptibility, the force of infection and the infected proportion can reach. The case of interest is a basic reproduction number at or above the threshold that the final susceptibility sets.

**Model.** In a population of $N$ individuals, each infection of an individual draws an independent random infectivity function $\lambda(t)$ and susceptibility function $\gamma(t)$ of the time $t$ since that infection: the individual is infectious with intensity $\lambda(t)$ during its infectious period $[0, \eta)$, where $\eta = \sup\{t \ge 0 : \lambda(t) > 0\}$, has zero susceptibility while infected, and then regains susceptibility gradually along $\gamma(t) \uparrow \gamma_*$, where $\gamma_* = \lim_{t\to\infty}\gamma(t)$ is the random final susceptibility. Throughout (Assumption 2.1(i) of the source), $0 \le \gamma_0(t), \gamma(t) \le 1$ almost surely and there is a deterministic constant $\lambda_* < \infty$ with $0 \le \lambda_0(t), \lambda(t) \le \lambda_*$ almost surely for all $t \ge 0$, where $(\lambda_0, \gamma_0)$ are the infectivity and susceptibility functions of an individual of the initial population, drawn i.i.d. over individuals; $\eta_0 = \sup\{t \ge 0 : \lambda_0(t) > 0\}$ is its remaining infectious period ($\eta_0 = 0$ for an initially susceptible individual), $\bar I(0) = \mathbb P(\eta_0 > 0)$ is the initially infected fraction, and $\bar\lambda_0(t) = \mathbb E[\lambda_0(t) \mid \eta_0 > 0]$. Infections occur at rate (susceptibility of the target) $\times$ (average force of infection). Let $\bar\lambda(t) = \mathbb E[\lambda(t)]$ and $R_0 = \int_0^\infty \bar\lambda(t)\,dt$. Let $(x, y)$ be the unique solution of

$$\begin{aligned}
x(t) &= \mathbb E\Bigl[\gamma_0(t)e^{-\int_0^t\gamma_0(r)y(r)dr}\Bigr] + \int_0^t \mathbb E\Bigl[\gamma(t-s)e^{-\int_s^t \gamma(r-s)y(r)dr}\Bigr]x(s)y(s)\,ds,\\
y(t) &= \bar I(0)\bar\lambda_0(t) + \int_0^t \bar\lambda(t-s)x(s)y(s)\,ds,
\end{aligned}$$

the deterministic limit of the average susceptibility $x$ and the average force of infection $y$ described in [FLLN for varying infectivity and waning immunity](flln-for-varying-infectivity-and-waning-immunity.md). When $(x, y)$ converges, write $(x_*, y_*)$ for its limit; the limit is disease-free when $y_* = 0$. The infected proportion is $\bar I(t) = \bar I(0)F_0^c(t) + \int_0^t F^c(t-s)x(s)y(s)\,ds$, the limiting fraction of individuals within their infectious period, where $F^c(t) = \mathbb P(\eta > t)$ and $F_0^c(t) = \mathbb P(\eta_0 > t \mid \eta_0 > 0)$. That susceptibility reaches $\gamma_*/2$ after an integrable time means that there is a random time $t_*$ with $\mathbb E[t_*] < \infty$ and $\gamma(t) \ge \gamma_*/2$ for all $t \ge t_*$.

Assumption 4.1 of the source asks that $\eta$ is integrable; $t \mapsto \gamma(t)$ is a.s. nondecreasing; and $(\lambda_0, \gamma_0)$ is $(0, 1)$ if $\chi = 0$ and $(\lambda(\cdot + \xi), \gamma(\cdot + \xi))$ if $\chi = 1$, where $\chi$ is Bernoulli with $\mathbb P(\chi = 1) = \bar I(0)$, independent of $(\lambda, \gamma, \eta, \xi)$, and $0 \le \xi \le \eta$ is the age of infection at time $0$.

**Theorem.** Under this assumption, if $R_0 > \mathbb E[1/\gamma_*]$, susceptibility reaches $\gamma_*/2$ after an integrable time, and $(x, y)$ converges, then either the limit is disease-free or $x_* = 1/R_0$ and $y_* > 0$ is the unique positive solution of

$$\int_0^\infty \mathbb E\Bigl[\exp\Bigl(-\int_0^s\gamma(r/y_*)\,dr\Bigr)\Bigr]ds = R_0,$$

in which case the infected proportion converges to $\bar I_* = \mathbb E[\eta]\,y_*/R_0$. At $R_0 = \mathbb E[1/\gamma_*]$ only the disease-free limit is possible.

## Expansion

At an endemic equilibrium, each new infection must on average produce exactly one more, which forces the mean susceptibility to $1/R_0$; the equation for $y_*$ balances the expected time until reinfection, as susceptibility recovers under a constant force $y_*$, against the infectious contribution.

## Sources

- Raphaël Forien, Guodong Pang, Étienne Pardoux and Arsene Brice Zotsa-Ngoufack, "Stochastic epidemic models with varying infectivity and waning immunity", The Annals of Applied Probability 35 (2025), 2175–2216, <https://doi.org/10.1214/25-aap2170>; numbering as in arXiv:2210.04667: Theorem 4.2(i).
