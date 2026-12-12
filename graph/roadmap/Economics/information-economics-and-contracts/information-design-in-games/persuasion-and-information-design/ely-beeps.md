# Ely beeps: optimal dynamic disclosure

To keep a vigilant agent working, a designer optimally reveals nothing until the agent's belief reaches its threshold and then sends occasional alarms that hold the no-alarm belief exactly at the threshold.

**Setting.** Continuous time. A binary state starts at $\omega_0=0$ and jumps permanently to $1$ at Poisson rate $\lambda>0$. An agent with belief $\mu_t=\Pr(\omega_t=1)$ works while $\mu_t\le p^*$, $p^*\in(0,1)$. The designer commits to a dynamic information policy and maximizes $\mathbb E\int_0^\infty e^{-rt}\mathbf 1\{\mu_t\le p^*\}\,dt$ with $r>0$.

**Theorem (Ely 2017).** An optimal policy discloses nothing until $t^*$ with $1-e^{-\lambda t^*}=p^*$; thereafter it sends a beep, revealing $\omega=1$, at rate $\beta$ when $\omega_t=1$ and never when $\omega_t=0$, where

$$
\dot\mu=\lambda(1-\mu)-\beta\mu(1-\mu)=0\ \text{ at }\mu=p^*\quad\Longrightarrow\quad\beta=\frac{\lambda}{p^*}.
$$

Absent a beep the belief stays at $p^*$, and after a beep the agent stops.

## Expansion

- Reduce to choosing a belief process satisfying the prediction-splitting constraint of the hidden Markov state.
- Concavify the designer's flow payoff in beliefs at each instant: it equals $1$ on $[0,p^*]$, whose concave closure on $[p^*,1]$ is linear toward $\mu=1$.
- Verify via the dynamic programming equation that delaying information and then beeping at the threshold attains the concavified value.

## Depends on

- [Dynamic information policy](dynamic-information-policy.md)

## Proof depends on

- [Dynamic information policy](dynamic-information-policy.md)
- [The value of persuasion is the concave closure at the prior](../../bayesian-persuasion/the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Sources

- [Ely, J. (2017). Beeps. American Economic Review 107, 31–53](https://doi.org/10.1257/aer.20150218)
