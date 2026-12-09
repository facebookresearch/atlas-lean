# Extinction threshold of an SEIR model with exposed-stage transmission and susceptible quarantine

**Model.** A closed population of size $N=S+E+I+E_r+R+D+Q$ is split into susceptible $S$, exposed (latent but infectious) $E$, symptomatic infected $I$, unreported recovered-from-exposed $E_r$, recovered $R$, dead $D$ and home-quarantined $Q$:

$$\begin{aligned}\dot S&=-\frac{\lambda_1}{N}SE-\frac{\lambda_2}{N}SI-\lambda_3S, & \dot E&=\frac{\lambda_1}{N}SE+\frac{\lambda_2}{N}SI-(\alpha_1+\alpha_2)E,\\ \dot I&=\alpha_1E-(\beta_1+\beta_2)I, & \dot E_r&=\alpha_2E,\quad \dot R=\beta_1I,\quad \dot D=\beta_2I,\quad \dot Q=\lambda_3S,\end{aligned}$$

with contact rates $\lambda_1$ (with exposed) and $\lambda_2$ (with infected), quarantine rate $\lambda_3\ge0$, incubation rate $\alpha_1$, recovery rate of exposed $\alpha_2$, recovery rate $\beta_1$ and death rate $\beta_2$, all positive except possibly $\lambda_3$.

Assume N>0. Let x be a solution on [0,∞) with nonnegative initial coordinates whose sum at time zero is N. For F=((λ₁,λ₂),(0,0)) and V=((α₁+α₂,0),(−α₁,β₁+β₂)), let R₀ be the spectral radius of FV⁻¹. If R₀<1, then E(t)→0 and I(t)→0 as t→∞.

## Expansion

Statement prerequisites:

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- H. Ben Fredj and F. Chérif, *Novel Corona virus disease infection in Tunisia: mathematical model and the impact of the quarantine strategy*, arXiv:2004.10321 (2020), Section 2 (model) and Sections 3.2–3.3 (reproduction number, extinction theorem, quarantine). <https://doi.org/10.48550/arXiv.2004.10321>
