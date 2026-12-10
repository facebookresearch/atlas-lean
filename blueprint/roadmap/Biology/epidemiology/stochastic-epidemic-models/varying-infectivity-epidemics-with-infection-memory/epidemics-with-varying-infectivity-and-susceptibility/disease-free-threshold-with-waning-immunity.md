# Disease-free threshold with waning immunity

This page is about the deterministic large-population limit of an epidemic model with varying infectivity and gradually waning immunity. It asks when the epidemic described by this limit dies out, in terms of the basic reproduction number and the random final susceptibility that individuals regain after an infection.

**Model.** In a population of $N$ individuals, each infection of an individual draws a random infectivity function $\lambda(t)$ and susceptibility function $\gamma(t)$ of the time $t$ since that infection, the pairs $(\lambda, \gamma)$ drawn at different infections being i.i.d.: the individual is infectious with intensity $\lambda(t)$ during its infectious period $[0, \eta)$, where $\eta = \sup\{t \ge 0 : \lambda(t) > 0\}$, has zero susceptibility while infected, and then regains susceptibility gradually. Throughout (Assumption 2.1(i) of the source), $0 \le \gamma_0(t), \gamma(t) \le 1$ almost surely and there is a deterministic constant $\lambda_* < \infty$ with $0 \le \lambda_0(t), \lambda(t) \le \lambda_*$ almost surely for all $t \ge 0$, where $(\lambda_0, \gamma_0)$ are the infectivity and susceptibility functions of an individual of the initial population, drawn i.i.d. over individuals; $\eta_0 = \sup\{t \ge 0 : \lambda_0(t) > 0\}$ is its remaining infectious period ($\eta_0 = 0$ for an initially susceptible individual), $\bar I(0) = \mathbb P(\eta_0 > 0)$ is the initially infected fraction, and $\bar\lambda_0(t) = \mathbb E[\lambda_0(t) \mid \eta_0 > 0]$. Infections occur at rate (susceptibility of the target) $\times$ (average force of infection). Let $\bar\lambda(t) = \mathbb E[\lambda(t)]$ and $R_0 = \int_0^\infty \bar\lambda(t)\,dt$, the mean number of infections caused by one infected individual in a fully susceptible population. Let $(x, y)$ be the unique solution of

$$\begin{aligned}
x(t) &= \mathbb E\Bigl[\gamma_0(t)e^{-\int_0^t\gamma_0(r)y(r)dr}\Bigr] + \int_0^t \mathbb E\Bigl[\gamma(t-s)e^{-\int_s^t \gamma(r-s)y(r)dr}\Bigr]x(s)y(s)\,ds,\\
y(t) &= \bar I(0)\bar\lambda_0(t) + \int_0^t \bar\lambda(t-s)x(s)y(s)\,ds,
\end{aligned}$$

the deterministic limit, as $N \to \infty$, of the average susceptibility $x$ and the average force of infection $y$ described in [FLLN for varying infectivity and waning immunity](flln-for-varying-infectivity-and-waning-immunity.md). When $t \mapsto \gamma(t)$ is nondecreasing, $\gamma_* = \lim_{t\to\infty}\gamma(t) \in [0, 1]$ is the random final susceptibility after an infection, and $\mathbb E[1/\gamma_*]$ is taken with $1/0 = +\infty$. All limits below are as $t \to \infty$.

**Theorem.** Assume (Assumption 4.1 of the source) that $\eta$ is integrable; $t \mapsto \gamma(t)$ is a.s. nondecreasing; and $(\lambda_0, \gamma_0)$ is $(0, 1)$ if $\chi = 0$ and $(\lambda(\cdot + \xi), \gamma(\cdot + \xi))$ if $\chi = 1$, where $\chi$ is Bernoulli with $\mathbb P(\chi = 1) = \bar I(0)$, independent of $(\lambda, \gamma, \eta, \xi)$, and $0 \le \xi \le \eta$ is the age of infection at time $0$. If $R_0 < \mathbb E[1/\gamma_*]$, then $\overline{\mathfrak S}_* = \lim_{t\to\infty}x(t)$ exists and $y(t) \to 0$: the epidemic dies out.

## Expansion

The threshold $\mathbb E[1/\gamma_*]$ replaces the classical $1$: if recovered individuals end up with susceptibility $\gamma_*$, a fully re-susceptible population can sustain transmission only if one infection produces enough secondary contacts to compensate the reduced susceptibility, averaged as $\mathbb E[1/\gamma_*]$ by the random final level.

## Sources

- Raphaël Forien, Guodong Pang, Étienne Pardoux and Arsene Brice Zotsa-Ngoufack, "Stochastic epidemic models with varying infectivity and waning immunity", The Annals of Applied Probability 35 (2025), 2175–2216, <https://doi.org/10.1214/25-aap2170>; numbering as in arXiv:2210.04667: Theorem 4.1.
