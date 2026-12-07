# Reproduction number of the carrier model with information-dependent vaccination

**Model.** For a disease with asymptomatic carriers (as in bacterial meningitis), split the population into susceptible $S$, vaccinated $V$, carriers $C$, infectious $I$ and recovered $R$, $N = S + V + C + I + R$, and let $M$ be an information index summarizing current and past prevalence. With exponentially fading memory of mean length $1/a$ and information proportional to prevalence, $M(t) = \int_{-\infty}^t k\, I(\tau)\, a e^{-a(t-\tau)}\, d\tau$, for a prevalence history $I$ that is continuous and for which this integral converges, the linear chain trick gives

$$\begin{aligned}
\dot S &= \Lambda - \lambda S - (\nu_0 + bM) S + \phi R - \mu S, \\
\dot V &= (\nu_0 + bM) S - \mu V, \\
\dot C &= \lambda S - (\sigma + \delta + \mu) C, \\
\dot I &= \sigma C - (\rho + \mu + d) I, \\
\dot R &= \delta C + \rho I - (\phi + \mu) R, \\
\dot M &= a (k I - M),
\end{aligned} \qquad \lambda = \beta \frac{\epsilon C + I}{N},$$

with all parameters positive and $\epsilon \ge 1$ the extra infectiousness of carriers. Vaccination is lifelong; immunity after recovery wanes at rate $\phi$; the information-dependent vaccination rate is $\nu(M) = \nu_0 + bM$.

**Invariant region (Proposition 1).** With $\tilde N = \Lambda/\mu$, the set

$$\Omega = \Bigl\{(S, V, C, I, R, M) \in \mathbb R^6_+ : 0 \le M \le k \tilde N,\ \tilde N \tfrac{\mu}{\mu + d} \le S + V + C + I + R \le \tilde N\Bigr\}$$

is positively invariant, and attracts every solution starting in $\mathbb R^6_+$ with $N > 0$: $\limsup_{t \to \infty} M \le k \tilde N$ and $\tilde N \frac{\mu}{\mu + d} \le \liminf_{t \to \infty} N \le \limsup_{t \to \infty} N \le \tilde N$.

**Disease-free equilibrium and $\mathcal R_0$.** The disease-free equilibrium is $E_0 = (S_0, V_0, 0, 0, 0, 0)$ with $S_0 = \Lambda/(\mu + \nu_0)$ and $V_0 = \nu_0 \Lambda/(\mu(\mu + \nu_0))$. Taking $(C, I)$ as infected compartments, the next-generation matrix gives

$$\mathcal R_0 = \frac{\beta \mu}{(\mu + \nu_0)(\sigma + \delta + \mu)} \Bigl(\epsilon + \frac{\sigma}{\rho + \mu + d}\Bigr).$$

The behavioural parameters $b$, $k$ and $a$ do not enter $\mathcal R_0$: information-driven vaccination responds to prevalence that is zero at $E_0$, so only the baseline rate $\nu_0$ shifts the threshold.

## Remarks

Buonomo, d'Onofrio, Kassa and Workineh define the information index by the integral (4) with the exponential kernel $K_a(t) = a e^{-at}$ of (9), and reduce the integro-differential system to (10) "through the linear chain trick" (Section 2); they leave implicit that the history of $I$ is continuous and that the integral converges, which the reduction needs.

The source states that $\Omega$ "is positively invariant and absorbing" (Proposition 1, Section 3; Theorem 1 of the preprint). Its proof shows $\limsup_{t \to \infty} N \le \tilde N$ and $\liminf_{t \to \infty} N \ge \tilde N \mu/(\mu + d)$ (printed with $\le$), and refers the rest to standard arguments. Read as entry into $\Omega$ in a finite time, "absorbing" fails, see the Expansion. The force of infection divides by $N$, so the source leaves $N > 0$ implicit.

## Expansion

Adding the first five equations gives $\dot N = \Lambda - \mu N - d I$, so $\Lambda - (\mu + d) N \le \dot N \le \Lambda - \mu N$, which keeps $N$ in $[\Lambda/(\mu + d), \Lambda/\mu]$ once it is there and drives it towards that interval otherwise; the $M$ equation then bounds $M$ in the same way by $k \tilde N$. At $E_0$, $S_0/N_0 = \mu/(\mu + \nu_0)$, so the new-infection matrix is $F = \frac{\beta \mu}{\mu + \nu_0} \begin{pmatrix} \epsilon & 1 \\ 0 & 0 \end{pmatrix}$ and the transition matrix is $V = \begin{pmatrix} \sigma + \delta + \mu & 0 \\ -\sigma & \rho + \mu + d \end{pmatrix}$. Since $F V^{-1}$ has rank one, its spectral radius is its $(1,1)$ entry: a carrier generates $\epsilon \beta$ infections per unit time over a carrier period $1/(\sigma + \delta + \mu)$, plus, with probability $\sigma/(\sigma + \delta + \mu)$, $\beta$ per unit time over an infectious period $1/(\rho + \mu + d)$, all scaled by the susceptible fraction.

Derived here, not stated in the source: $\Omega$ is not absorbing, if absorbing means that every solution starting in $\mathbb R^6_+$ enters $\Omega$ after a finite time. Start at $S(0) = 2\tilde N$ and $V(0) = C(0) = I(0) = R(0) = M(0) = 0$. Then the force of infection vanishes, so $C$, $I$, $R$ and $M$ stay $0$, and $\dot N = \Lambda - \mu N$ gives $N(t) = \tilde N (1 + e^{-\mu t}) > \tilde N$ for every $t \ge 0$: the solution never enters $\Omega$, although it approaches it. The bound on $M$ follows from the one on $N$: $\dot M = a(kI - M)$ and $\limsup I \le \limsup N \le \tilde N$ give $\limsup M \le k \tilde N$.

Derived here, not stated in the source: for a continuous history $I$ along which the integral converges, $M(t) = k a e^{-at} \int_{-\infty}^t I(\tau) e^{a\tau}\, d\tau$, and the fundamental theorem of calculus gives $\dot M = a(kI - M)$ at every $t$; a bounded continuous history satisfies both conditions, and without continuity the identity holds only for almost every $t$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- B. Buonomo, A. d'Onofrio, S. M. Kassa, Y. H. Workineh, "Modeling the effects of information-dependent vaccination behavior on meningitis transmission", *Mathematical Methods in the Applied Sciences* 45(2) (2022), 732–748, Section 2 (the model (10), with the information index (4), the kernel (9) and the linear chain trick) and Section 3 (Proposition 1 and its proof, the disease-free equilibrium (13) and the basic reproduction number (14)). <https://doi.org/10.1002/mma.7808>
- B. Buonomo, A. d'Onofrio, S. M. Kassa, Y. H. Workineh, "Modeling the effects of information-dependent vaccination behavior on meningitis transmission", arXiv:2005.11823 (2020), version 1, Section 2 (the model) and Section 3 (Theorem 1, the published Proposition 1; disease-free equilibrium and basic reproduction number). <https://doi.org/10.48550/arXiv.2005.11823>
