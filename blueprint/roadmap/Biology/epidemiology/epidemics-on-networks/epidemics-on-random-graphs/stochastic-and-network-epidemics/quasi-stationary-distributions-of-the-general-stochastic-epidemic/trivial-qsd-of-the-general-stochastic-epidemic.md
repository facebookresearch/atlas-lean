# Trivial QSD of the general stochastic epidemic

This page concerns the general (Markovian) stochastic SIR epidemic absorbed at extinction, when the number of infectives first reaches zero. It asks what law the epidemic settles into when it is conditioned on not yet being extinct, that is, what form its quasi-stationary distribution takes.

**Quasi-stationarity.** Let $(X_t)_{t\ge0}$ be a continuous-time Markov chain on a finite set $S' = S \cup \Delta$ that is absorbed in $\Delta$ at time $\tau = \inf\{t : X_t \in \Delta\}$. A probability measure $\nu$ on $S$ is a *quasi-stationary distribution* (QSD) if $\mathbb{P}_\nu(X_t \in A \mid \tau > t) = \nu(A)$ for all $t \ge 0$ and $A \subseteq S$. The *point mass* $\delta_x$ at a state $x$ is the probability measure with $\delta_x(A) = 1$ if $x \in A$ and $\delta_x(A) = 0$ otherwise.

**Model.** The general (Markovian) stochastic SIR epidemic in a closed population of size $N+1$ is the chain $(S_t, I_t)$ with $S_t + I_t + R_t = N + 1$, started from $(S_0, I_0) = (N, 1)$, with transitions

$$
(s,i) \to (s-1, i+1) \ \text{at rate } \beta s i, \qquad (s,i) \to (s, i-1) \ \text{at rate } \mu i,
$$

where $\beta > 0$ is the infection rate and $\mu > 0$ the removal rate. States with $i = 0$ are absorbing. The state space is $S' = \{(s,i) \in \mathbb{Z}^2 : 0 \le s \le N,\ 0 \le i \le N+1-s\}$. The *natural absorbing set* is $\Delta = \{i = 0\}$, the states with no infectives, reached at $\tau = \inf\{t > 0 : I_t = 0\}$, and the transient set is $S = S' \setminus \Delta$, the states with $i \ge 1$. The chain is *strictly evolutionary* if it never returns to a state it has left, and *reducible* if its transient states do not all communicate.

**Theorem.** With the natural absorbing set $\{i = 0\}$, the chain is strictly evolutionary (reducible), and its QSD is a point mass on the last transient state before absorption: all quasi-stationary mass sits on a single state, so the QSD carries no information about the epidemic's course.

## Depends on

- [Almost-sure existence of the SIR chain](../../../../stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/ae-is-chain-path-sir.md)

## Proof depends on

None.

## Proof sketch

For a reducible chain whose generator restricted to $S$ has leading eigenvalue $-\lambda$ of geometric multiplicity one, there is a unique QSD from which the communicating class $S_{a(\lambda)}$ attaining $\lambda$ is accessible; it solves $\nu Q = -\lambda\nu$ (van Doorn and Pollett). Since the SIR chain only moves by $(-1,+1)$ and $(0,-1)$, every state is its own class, and the eigenvalues of the restricted generator are minus the total exit rates $i(\beta s + \mu)$. The leading eigenvalue is attained at the state with the smallest exit rate, which with natural absorption is a state just before extinction; this gives the point mass.

## Sources

- Iddo Ben-Ari, Elcio Lebensztayn and Lucas Sousa Santos, "On quasi-stationary distributions for stochastic rumor models", *Chaos, Solitons & Fractals* 212 (2026), 119146, <https://doi.org/10.1016/j.chaos.2026.119146>. Preprint version: arXiv:2511.23390 (2025), Section 5, subsection "SIR model" (result credited to Artalejo et al. (2010)), <https://doi.org/10.48550/arXiv.2511.23390>.
