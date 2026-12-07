# Non-trivial SIR QSD under modified absorption

This page concerns the general (Markovian) stochastic SIR epidemic started from one infective and absorbed not at extinction but when the number of infectives first drops to at most one after the first jump. It asks when this modified absorption admits a quasi-stationary distribution that charges every transient state.

**Quasi-stationarity.** Let $(X_t)_{t\ge0}$ be a continuous-time Markov chain on a finite set $S' = S \cup \Delta$ that is absorbed in $\Delta$ at time $\tau = \inf\{t : X_t \in \Delta\}$. A probability measure $\nu$ on $S$ is a *quasi-stationary distribution* (QSD) if $\mathbb{P}_\nu(X_t \in A \mid \tau > t) = \nu(A)$ for all $t \ge 0$ and $A \subseteq S$; it is a *quasi-limiting distribution* (Yaglom limit) for an initial law $\mu$ if $\mathbb{P}_\mu(X_t \in A \mid \tau > t) \to \nu(A)$ as $t \to \infty$. The *point mass* $\delta_x$ at a state $x$ is the probability measure with $\delta_x(A) = 1$ if $x \in A$ and $\delta_x(A) = 0$ otherwise.

**Model.** The general (Markovian) stochastic SIR epidemic in a closed population of size $N+1$ is the chain $(S_t, I_t)$ with $S_t + I_t + R_t = N + 1$, started from $(S_0, I_0) = (N, 1)$, with transitions

$$
(s,i) \to (s-1, i+1) \ \text{at rate } \beta s i, \qquad (s,i) \to (s, i-1) \ \text{at rate } \mu i,
$$

where $\beta > 0$ is the infection rate and $\mu > 0$ the removal rate. States with $i = 0$ are absorbing.

**Modified absorption.** Let $\hat\Xi = \inf\{t > 0 : I_t \ne I_0\}$ be the first jump time and declare the process absorbed at

$$
\tau^* = \inf\{t > \hat\Xi : I_t \le 1\},
$$

i.e. when the number of infectives first drops to at most one after leaving the initial state (so a direct removal $(N,1) \to (N,0)$ is absorption too), with transient set $\{(N,1)\} \cup \{(s,i) : i \ge 2,\ s + i \le N + 1\}$. The source prints $\inf\{t > \Xi : I_t = 1\}$, which omits absorption at $I = 0$: from $(N,1)$ the chain moves to $(N,0)$ with probability $\mu/(\beta N + \mu) > 0$, after which $I_t = 1$ never occurs, so an extinct path would count as surviving for ever and no law charging $(N,1)$ could be quasi-stationary. Quasi-stationarity for $\tau^*$ is understood with $\tau^*$ in place of $\tau$ and this transient set in place of $S$. For an initial law $\rho$, the *conditioned law* at time $t$ is the law of $(S_t, I_t)$ given $\tau^* > t$ under $\rho$.

**Theorem.** With this corrected absorption time, there is a non-trivial QSD $\nu_{\mathrm{SIR}}$ for $\tau^*$, positive on every transient state, if and only if $\mu > \beta N$. In that case $\nu_{\mathrm{SIR}}$ is the quasi-limiting distribution of the chain started from $(N,1)$, while for every initial law $\rho$ with $\rho(N,1) = 0$ the conditioned law converges to the point mass at $(0,2)$.

The condition says the removal rate must exceed the total initial infection pressure, so in this framework a non-trivial QSD exists only for strongly subcritical epidemics; the ratio-of-expectations distribution is the more useful long-term descriptor otherwise.

## Depends on

- [Almost-sure existence of the SIR chain](../../../../stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/ae-is-chain-path-sir.md)

## Proof depends on

None.

## Proof sketch

For a reducible chain whose generator restricted to $S$ has leading eigenvalue $-\lambda$ of geometric multiplicity one, there is a unique QSD from which the communicating class $S_{a(\lambda)}$ attaining $\lambda$ is accessible; it solves $\nu Q = -\lambda\nu$ and is also the Yaglom limit for initial laws from which $S_{a(\lambda)}$ is accessible (van Doorn and Pollett). Since the SIR chain only moves by $(-1,+1)$ and $(0,-1)$, every state is its own class, and the eigenvalues of the restricted generator are minus the total exit rates $i(\beta s + \mu)$. Under modified absorption one wants the leading eigenvalue to belong to $(N,1)$, the class accessing all others, with exit rate $\beta N + \mu$. The smallest competing exit rate among states with $i \ge 2$ is $2\mu$, attained at $(0,2)$, so $(N,1)$ dominates exactly when $2\mu > \beta N + \mu$, i.e. $\mu > \beta N$. The QSD is then explicit as a sum over lattice paths from $(N,1)$ of products of ratios $\rho_j/(\lambda_j - \lambda_0)$ of transition rates to exit-rate gaps, obtained from the asymptotics of sums of independent exponential holding times.

## Sources

- Iddo Ben-Ari, Elcio Lebensztayn and Lucas Sousa Santos, "On quasi-stationary distributions for stochastic rumor models", *Chaos, Solitons & Fractals* 212 (2026), 119146, <https://doi.org/10.1016/j.chaos.2026.119146>. Preprint version: arXiv:2511.23390 (2025), Theorem 5.2, <https://doi.org/10.48550/arXiv.2511.23390>.
