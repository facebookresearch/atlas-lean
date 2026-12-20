# Confidence events and saturated arms for fixed-scale Thompson sampling

Consider Gaussian Thompson sampling with fixed scale $v$, dimension $d$, horizon $T$, noise parameter $R$
and confidence parameter $\delta$. In round $t$, evaluate each arm $i$ against the same matrix $B(t)$ of past plays,
whether or not $i$ is chosen. Write

$$
s_{t,i}=\sqrt{b_i(t)^\top B(t)^{-1}b_i(t)},\qquad
\ell(T)=R\sqrt{d\ln(T^3)\ln(1/\delta)}+1,\qquad
g(T)=v\sqrt{4d\ln(Td)}+\ell(T).
$$

The two confidence events compare the scores of all arms, first for the estimate $\hat\mu(t)$ against the
true parameter $\mu$, then for the sample $\tilde\mu(t)$ against the estimate:

$$
\begin{aligned}
E^\mu(t)&=\{\forall i:\ |b_i(t)^\top(\hat\mu(t)-\mu)|\le \ell(T)s_{t,i}\},\\
E^\theta(t)&=\{\forall i:\ |b_i(t)^\top(\tilde\mu(t)-\hat\mu(t))|\le v\sqrt{4d\ln(Td)}\,s_{t,i}\}.
\end{aligned}
$$

For a chosen optimal arm $a^*(t)$, the set of *saturated* arms is

$$
C(t)=\{i:g(T)s_{t,i}<\ell(T)s_{t,a^*(t)}\}.
$$

An arm outside $C(t)$ is *unsaturated*, including in the case of equality.

## Depends on

- [Contextual bandits with a shared linear payoff parameter](shared-parameter-contextual-bandit.md)
- [Gaussian Thompson sampling with a fixed scale](fixed-scale-gaussian-thompson-sampling.md)
- [Quadratic form of an action in the inverse Gram matrix](../../multi-armed-bandits/linear-bandits/elliptical-quadratic.md) (the case $i=a(t)$)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Sources

- S. Agrawal and N. Goyal, [*Thompson Sampling for Contextual Bandits with Linear Payoffs*](https://proceedings.mlr.press/v28/agrawal13.pdf), ICML 2013, PMLR 28(3), §3.2, Definitions 1–5 (p. 132).
