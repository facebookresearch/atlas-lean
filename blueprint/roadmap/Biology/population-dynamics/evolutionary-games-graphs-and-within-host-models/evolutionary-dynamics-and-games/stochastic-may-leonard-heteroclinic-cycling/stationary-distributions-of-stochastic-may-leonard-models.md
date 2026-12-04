# Stationary distributions of stochastic May–Leonard models

**Mean-field model.** Three competing species with counts $N_1, N_2, N_3$, system size $\Omega > 0$ and cyclic competition coefficients $\alpha, \beta \ge 0$ (indices mod $3$) follow

$$\frac{dN_i}{dt} = N_i\Big(r - \frac{N_i}{\Omega} - \frac{\alpha}{\Omega} N_{i+1} - \frac{\beta}{\Omega} N_{i+2}\Big).$$

Demographic noise is introduced by a stochastic mass-action reaction network on $\mathbb Z_{\ge 0}^3$ with reactions, for each $i$,

$$A_i \xrightarrow{b} 2A_i, \qquad 2A_i \xrightarrow{2/\Omega} A_i, \qquad A_i + A_{i+1} \xrightarrow{\alpha/\Omega} A_{i+1}, \qquad A_i + A_{i+2} \xrightarrow{\beta/\Omega} A_{i+2},$$

plus, in the **general variance model**, individual death $A_i \xrightarrow{d} \emptyset$ with $b - d = r > 0$. The **minimal model** has no individual death and $b = r$. Both have the same mean-field limit. The homocidal reaction $2A_i \to A_i$ fires with the mass-action propensity $\tfrac{2}{\Omega} \cdot \tfrac{N_i (N_i - 1)}{2} = N_i (N_i - 1)/\Omega$. A stationary distribution is a probability law $p$ on $\mathbb Z_{\ge 0}^3$ that solves $dp/dt = 0$ in the master equation of the chain.

**Proposition 1 (total extinction).** In the general variance model with $d > 0$, the unique stationary distribution is $\pi = \delta_{(0,0,0)}$. From every initial condition, all three species go extinct with probability one.

**Proposition 2 (single-species persistence).** If $\alpha + \beta > 0$, the minimal model has exactly four extremal (ergodic) stationary distributions, and every stationary distribution is a convex combination of them: $\delta_{(0,0,0)}$ and, for each $i \in \{1,2,3\}$,

$$\pi(N) = \frac{(r\Omega)^{N_i}}{N_i!\,\big(e^{r\Omega} - 1\big)}\ \delta(N_{i+1})\,\delta(N_{i+2}), \qquad N_i \ge 1,$$

a zero-truncated Poisson law of mean parameter $r\Omega$ for the surviving species, the others being extinct. Proposition 2's "four distinct stationary distributions" are the four **extremal** ones; their convex mixtures are stationary too.

## Remarks

Barendregt and Thomas take $\alpha, \beta \ge 0$ (Introduction, after Eq. (1); Appendix B). They state Proposition 2 without the condition $\alpha + \beta > 0$: the minimal model "has four distinct stationary distributions" (Proposition 2), and "the four stationary distributions described in Proposition 2 are the only possible stationary distributions for the system" (Appendix C, Remark). This fails at $\alpha = \beta = 0$; see the Expansion.

They read Proposition 1 as total extinction "in the long-time limit, independent of initial conditions, with probability one" (the paragraph after Proposition 1). They recall that the mean-field model, for $\alpha + \beta > 2$ with $\alpha < 1$ or $\beta < 1$, "undergoes heteroclinic cycling", after May and Leonard (1975) (Introduction, after Eq. (1)).

## Expansion

With individual deaths, the origin is absorbing and reachable from every state, so every other state is transient and all stationary mass sits at extinction even though the deterministic model never reaches it; this mirrors the classical contrast between mean-field equilibria and stochastic extinction. Without individual deaths, a lone species can only lose individuals by pairwise homocidal competition, which needs two individuals, so the state with one survivor and zero for the others is a closed class that never reaches $0$. On that one-dimensional class the birth rate $rN$ and death rate $N(N-1)/\Omega$ satisfy detailed balance $\pi(N+1)/\pi(N) = r\Omega/(N+1)$, which yields the truncated Poisson law; equivalently it is the complex-balanced product-form distribution of Anderson and Kurtz restricted to the closed class. Two species go extinct quickly in both models, and only the death mechanism decides whether the third persists, showing that the long-time behavior of noisy heteroclinic cycles depends on the microscopic noise model, not only on the mean-field equations.

Derived here, not stated in the source: at $\alpha = \beta = 0$ the three species evolve as independent birth–death chains, each with birth rate $rN$ and death rate $N(N-1)/\Omega$, whose law $\tau(N) = (r\Omega)^N/\big(N!\,(e^{r\Omega} - 1)\big)$, $N \ge 1$, is stationary; so the product $\pi(N) = \tau(N_1)\,\tau(N_2)\,\delta(N_3)$ is a stationary distribution of the minimal model. It charges the state $(1, 1, 0)$, where the four laws of Proposition 2 and all their convex combinations vanish, so the minimal model then has more than four extremal stationary distributions.

## Sources

- N. W. Barendregt, P. J. Thomas, "Heteroclinic cycling and extinction in May-Leonard models with demographic stochasticity", Journal of Mathematical Biology 86(2) (2023) 30, Introduction (Eq. (1) and the paragraph after it), Equations (3)-(15), Propositions 1-2 and the paragraph after Proposition 1, Appendix A (Eq. (A5)), and the proofs in Appendices B-C (the master equation (B1) and the Remark after the proof of Proposition 2), <https://doi.org/10.1007/s00285-022-01859-4>, PMCID PMC9839821.
