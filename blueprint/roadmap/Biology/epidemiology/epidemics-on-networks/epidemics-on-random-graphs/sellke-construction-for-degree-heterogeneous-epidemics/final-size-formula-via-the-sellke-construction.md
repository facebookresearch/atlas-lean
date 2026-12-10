# Final-size formula via the Sellke construction

This page concerns the final number of removed individuals in a stochastic epidemic among individuals of different degrees. It asks how this final size can be read off from the degrees, resistances and infectious periods sampled in the Sellke construction, without simulating the epidemic in time.

**Model (discrete heterogeneous stochastic epidemic).** A population of $N$ individuals is given. Individual $i$ has an integer *degree* $K_i \sim D$ (probabilities $d_k$), an infectious period $T_i \sim \Gamma$ with values in $[0,\infty)$, and a state $X_i(t) \in \{S, I, R\}$. Each pair $i, j$ makes contacts at the points of a Poisson process of rate $\tau K_i K_j$; a contact between a susceptible and an infective makes the susceptible infective, and an individual infected at time $t$ is removed at time $t + T_i$. All degrees, periods and contact processes are independent. Here $\tau > 0$ is the transmission parameter.

**Sellke construction.** Give each initially susceptible individual a *resistance* $Q_i \sim \mathrm{Exp}(K_i)$, independent of everything else, and give initial infectives resistance $0$. Define the *infectious pressure*

$$ \Lambda(t) = \tau \int_0^t \sum_{j=1}^N K_j\, \mathbf 1_{\{X_j(u) = I\}}\, du, $$

and let a susceptible become infective at the first time $t$ with $Q_i < \Lambda(t)$. Here $\mathrm{Exp}(K_i)$ is the exponential law with rate $K_i$, and $\mathbf 1_{\{\cdot\}}$ is the indicator of an event.

**Theorem (final size).** Let $Z = \lim_{t\to\infty} \sum_{j=1}^N \mathbf 1_{\{X_j(t) = R\}}$ be the final number of removed individuals. Sample degrees, resistances and infectious periods as in the Sellke construction and index individuals so that $Q_1 \le Q_2 \le \dots \le Q_N$ (initial infectives first). Then

$$ Z = \min\Big\{ i \ :\ Q_{i+1} > \tau \sum_{j=1}^{i} K_j T_j \Big\}, $$

with the convention $Q_{N+1} = \infty$.

## Expansion

In the Sellke picture individuals are infected in increasing order of resistance, and the total pressure accumulated by the first $i$ infected individuals over their whole infectious periods is $\tau \sum_{j \le i} K_j T_j$; the epidemic stops at the first $i$ for which the next resistance exceeds this pressure. Evaluating the final size thus needs only sorting and a cumulative sum, which makes large final-size samples cheap and allows heavy-tailed degree laws such as a truncated Zipf law, where the second moment $\mathbb E_D[K^2]$ grows with the truncation point and the reproduction number $\rho = \beta\,\mathbb E_D[K^2]\,\mathbb E_\Gamma[T]$ loses its threshold role at finite size.

## Sources

- Thomas House, "Non-Markovian stochastic epidemics in extremely heterogeneous populations", arXiv:1403.2878 (2014), Section 2.3 (Theorem 3). <https://doi.org/10.48550/arXiv.1403.2878>. Published version: Mathematical Modelling of Natural Phenomena 9(2) (2014), 153–160, <https://doi.org/10.1051/mmnp/20149210>; locators above refer to the arXiv version.
