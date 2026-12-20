# Reproduction number of the carrier model with information-dependent vaccination

**Model.** For a disease with asymptomatic carriers (as in bacterial meningitis), split the population into susceptible $S$, vaccinated $V$, carriers $C$, infectious $I$ and recovered $R$, $N = S + V + C + I + R$, and let $M$ be an information index summarizing current and past prevalence. With exponentially fading memory of mean length $1/a$ and information proportional to prevalence, $M(t) = \int_{-\infty}^t k\, I(\tau)\, a e^{-a(t-\tau)}\, d\tau$, the linear chain trick gives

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

is positively invariant and absorbing.

**Disease-free equilibrium and $\mathcal R_0$.** The disease-free equilibrium is $E_0 = (S_0, V_0, 0, 0, 0, 0)$ with $S_0 = \Lambda/(\mu + \nu_0)$ and $V_0 = \nu_0 \Lambda/(\mu(\mu + \nu_0))$. Taking $(C, I)$ as infected compartments, the next-generation matrix gives

$$\mathcal R_0 = \frac{\beta \mu}{(\mu + \nu_0)(\sigma + \delta + \mu)} \Bigl(\epsilon + \frac{\sigma}{\rho + \mu + d}\Bigr).$$

Buonomo, d'Onofrio, Kassa and Workineh, arXiv:2005.11823v1, Section 6: "The BRN of the model does not depend on the information-related parameters" (BRN abbreviates the basic reproduction number $\mathcal R_0$, Section 3).

## Remarks

**The source's version.**

Buonomo, d'Onofrio, Kassa and Workineh, arXiv:2005.11823v1, Section 2: with this choice the integro-differential system can be reduced to ordinary differential equations by the *linear chain trick*, which the authors count as its advantage.

Buonomo, d'Onofrio, Kassa and Workineh, arXiv:2005.11823v1, Theorem 1: the set it defines there is absorbing and positively invariant.

Buonomo, d'Onofrio, Kassa and Workineh, arXiv:2005.11823v1, proof of Theorem 1: it derives $\limsup_{t\rightarrow\infty}N(t)\leq\tilde{N}$ and $\liminf_{t\rightarrow\infty}N(t)\leq\frac{\Lambda}{\mu+d}=\tilde{N}\frac{\mu}{\mu+d}$, and leaves the remaining steps to standard arguments.

## Expansion

Adding the first five equations gives $\dot N = \Lambda - \mu N - d I$, so $\Lambda - (\mu + d) N \le \dot N \le \Lambda - \mu N$, which keeps $N$ in $[\Lambda/(\mu + d), \Lambda/\mu]$ once it is there and drives it towards that interval otherwise; the $M$ equation then bounds $M$ in the same way by $k \tilde N$. At $E_0$, $S_0/N_0 = \mu/(\mu + \nu_0)$, so the new-infection matrix is $F = \frac{\beta \mu}{\mu + \nu_0} \begin{pmatrix} \epsilon & 1 \\ 0 & 0 \end{pmatrix}$ and the transition matrix is $V = \begin{pmatrix} \sigma + \delta + \mu & 0 \\ -\sigma & \rho + \mu + d \end{pmatrix}$. Since $F V^{-1}$ has rank one, its spectral radius is its $(1,1)$ entry: a carrier generates $\epsilon \beta$ infections per unit time over a carrier period $1/(\sigma + \delta + \mu)$, plus, with probability $\sigma/(\sigma + \delta + \mu)$, $\beta$ per unit time over an infectious period $1/(\rho + \mu + d)$, all scaled by the susceptible fraction.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- B. Buonomo, A. d'Onofrio, S. M. Kassa, Y. H. Workineh, "Modeling the effects of information-dependent vaccination behavior on meningitis transmission", *Mathematical Methods in the Applied Sciences* 45(2) (2022), 732–748, Section 2 (the model (10), with the information index (4), the kernel (9) and the linear chain trick) and Section 3 (Proposition 1 and its proof, the disease-free equilibrium (13) and the basic reproduction number (14)). <https://doi.org/10.1002/mma.7808>
- B. Buonomo, A. d'Onofrio, S. M. Kassa, Y. H. Workineh, "Modeling the effects of information-dependent vaccination behavior on meningitis transmission", arXiv:2005.11823 (2020), version 1, Section 2 (the model) and Section 3 (Theorem 1, the published Proposition 1; disease-free equilibrium and basic reproduction number). <https://doi.org/10.48550/arXiv.2005.11823>
