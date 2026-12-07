# Invariant region of the meningitis carrier model

This page concerns a compartmental model of a disease with asymptomatic carriers, such as bacterial meningitis, in which the vaccination rate grows with an information index on past prevalence. It asks which bounded region of the state space keeps the solutions that enter it and holds them in the long run.

**Model.** For a disease with asymptomatic carriers (as in bacterial meningitis), split the population into susceptible $S$, vaccinated $V$, carriers $C$, infectious $I$ and recovered $R$, $N = S + V + C + I + R$, and let $M$ be an information index summarizing current and past prevalence. With exponentially fading memory of mean length $1/a$ and information proportional to prevalence, $M(t) = \int_{-\infty}^t k\, I(\tau)\, a e^{-a(t-\tau)}\, d\tau$, for a prevalence history $I$ that is continuous and for which this integral converges, the linear chain trick gives

$$\begin{aligned}
\dot S &= \Lambda - \lambda S - (\nu_0 + bM) S + \phi R - \mu S, \\
\dot V &= (\nu_0 + bM) S - \mu V, \\
\dot C &= \lambda S - (\sigma + \delta + \mu) C, \\
\dot I &= \sigma C - (\rho + \mu + d) I, \\
\dot R &= \delta C + \rho I - (\phi + \mu) R, \\
\dot M &= a (k I - M),
\end{aligned} \qquad \lambda = \beta \frac{\epsilon C + I}{N},$$

with all parameters positive and $\epsilon \ge 1$ the extra infectiousness of carriers. Here $\Lambda$ is the constant recruitment rate, $\mu$ the natural death rate, $d$ the disease-induced death rate, $\beta$ the transmission rate of infectious individuals, $\sigma$ the rate at which carriers become infectious, $\delta$ the recovery rate of carriers, $\rho$ the recovery rate of infectious individuals, $\nu_0$ the baseline vaccination rate, $b$ the slope of the vaccination rate with respect to $M$, and $k = h/\tilde N$ the information coefficient, with $h$ the information coverage and $\tilde N = \Lambda/\mu$. Vaccination is lifelong; immunity after recovery wanes at rate $\phi$; the information-dependent vaccination rate is $\nu(M) = \nu_0 + bM$. $\mathbb R^6_+$ denotes the set of points of $\mathbb R^6$ with all coordinates nonnegative.

**Proposition.** With $\tilde N = \Lambda/\mu$, the set

$$\Omega = \Bigl\{(S, V, C, I, R, M) \in \mathbb R^6_+ : 0 \le M \le k \tilde N,\ \tilde N \tfrac{\mu}{\mu + d} \le S + V + C + I + R \le \tilde N\Bigr\}$$

is positively invariant, and attracts every solution starting in $\mathbb R^6_+$ with $N > 0$: $\limsup_{t \to \infty} M \le k \tilde N$ and $\tilde N \frac{\mu}{\mu + d} \le \liminf_{t \to \infty} N \le \limsup_{t \to \infty} N \le \tilde N$.

## Expansion

Adding the first five equations gives $\dot N = \Lambda - \mu N - d I$, so $\Lambda - (\mu + d) N \le \dot N \le \Lambda - \mu N$, which keeps $N$ in $[\Lambda/(\mu + d), \Lambda/\mu]$ once it is there and drives it towards that interval otherwise; the $M$ equation then bounds $M$ in the same way by $k \tilde N$.

Derived here, not stated in the source: $\Omega$ is not absorbing, if absorbing means that every solution starting in $\mathbb R^6_+$ enters $\Omega$ after a finite time. Start at $S(0) = 2\tilde N$ and $V(0) = C(0) = I(0) = R(0) = M(0) = 0$. Then the force of infection vanishes, so $C$, $I$, $R$ and $M$ stay $0$, and $\dot N = \Lambda - \mu N$ gives $N(t) = \tilde N (1 + e^{-\mu t}) > \tilde N$ for every $t \ge 0$: the solution never enters $\Omega$, although it approaches it. The bound on $M$ follows from the one on $N$: $\dot M = a(kI - M)$ and $\limsup I \le \limsup N \le \tilde N$ give $\limsup M \le k \tilde N$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Buonomo, A. d'Onofrio, S. M. Kassa, Y. H. Workineh, "Modeling the effects of information-dependent vaccination behavior on meningitis transmission", *Mathematical Methods in the Applied Sciences* 45(2) (2022), 732–748, Proposition 1 (Section 3). <https://doi.org/10.1002/mma.7808>
- B. Buonomo, A. d'Onofrio, S. M. Kassa, Y. H. Workineh, "Modeling the effects of information-dependent vaccination behavior on meningitis transmission", arXiv:2005.11823 (2020), version 1, Theorem 1 (Section 3). <https://doi.org/10.48550/arXiv.2005.11823>
