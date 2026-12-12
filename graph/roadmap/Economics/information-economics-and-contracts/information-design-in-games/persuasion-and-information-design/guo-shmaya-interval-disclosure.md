# Guo–Shmaya interval structure of optimal disclosure

When the receiver privately knows how skeptical she is, the sender's optimal menu of signals recommends acceptance to each receiver type on an interval of states, and the intervals shrink as skepticism rises.

**Setting.** State $\omega\in[0,1]$ and ordered receiver type $t$ have a joint common prior with a density relative to an atomless state measure and a type measure. The type set is closed and bounded below. In the baseline model the receiver's payoff from acceptance is $u(\omega)$ (negative below a quality cutoff and nonnegative above it), rejection pays zero, and the sender maximizes acceptance probability. The conditional laws of quality satisfy increasing MLR: for $t'>t$, higher $t'$ is weakly more optimistic in the likelihood-ratio order. Under the paper's continuity conditions the sender commits to public disclosure or to a report-contingent recommendation mechanism.

**Theorem (Guo and Shmaya 2019).** There is an optimal incentive-compatible mechanism in which each type $r$ is recommended to accept exactly on an interval $I_r\subseteq[0,1]$, and

$$
t<t'\ \Longrightarrow\ I_t\subseteq I_{t'} .
$$

The optimal public cutoff mechanism attains the same value as the optimal report-contingent mechanism; an acceptance interval for a less optimistic type need not contain every quality at which that type would accept under full information.

## Expansion

- By a revelation principle, restrict to direct mechanisms with obedient recommendations and truthful type reports.
- A swap argument moving acceptance probability across states improves the sender while preserving obedience and truth-telling, using the ratio condition.
- Nestedness follows because more skeptical types face tighter obedience constraints at low states.

## Depends on

- [Bayesian persuasion with signals](../../bayesian-persuasion/bayesian-persuasion-with-signals.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](../../bayesian-persuasion/signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- [Guo, Y. and Shmaya, E. (2019). The Interval Structure of Optimal Disclosure. Econometrica 87, 653–675](https://doi.org/10.3982/ecta15668)
