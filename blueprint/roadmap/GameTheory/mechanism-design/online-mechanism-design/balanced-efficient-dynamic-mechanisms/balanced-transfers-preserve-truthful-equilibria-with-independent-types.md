# Balanced transfers preserve truthful equilibria with independent types

Let $(\chi, \psi)$ be a direct Markov mechanism, as in [the dynamic model](dynamic-mechanisms-and-the-team-mechanism.md), with bounded transfers in which truthtelling is a perfect Bayesian equilibrium, and suppose types are independent. Let

$$
\Psi^i(\theta) = \psi_i(\theta) + \delta\, \mathbb E_{\mu(\chi(\theta), \theta)} \Psi^i(\tilde\theta)
$$

and, for current state $\theta$ and previous state $\bar\theta$,

$$
\gamma^i(\theta^i, \bar\theta) = \mathbb E_{\mu(\chi(\bar\theta), \bar\theta)} \Psi^i(\theta^i, \tilde\theta^{-i}) - \mathbb E_{\mu(\chi(\bar\theta), \bar\theta)} \Psi^i(\tilde\theta), \qquad \bar\psi_i(\theta, \bar\theta) = \gamma^i(\theta^i, \bar\theta) - \frac{1}{I - 1} \sum_{j \ne i} \gamma^j(\theta^j, \bar\theta).
$$

Then $\sum_i \bar\psi_i = 0$ and truthtelling is a perfect Bayesian equilibrium of the balanced mechanism $(\chi, \bar\psi)$.

## Proof sketch

With independent types, if agent $j$ reports truthfully the expectation of $\gamma^j$ given the previous reports is zero whatever the others report, so by iterated expectations the others' incentive terms cannot be manipulated. A one-period misreport by agent $i$ changes the expected present value of its own balanced transfers exactly as it changes that of its original transfers, so the gain from deviating is the same as in $(\chi, \psi)$, which is nonpositive.

## Depends on

- [Dynamic mechanisms and the team mechanism](dynamic-mechanisms-and-the-team-mechanism.md)

## Proof depends on

None.

## Sources

- Susan Athey and Ilya Segal, "An Efficient Dynamic Mechanism", Econometrica 81(6) (2013), 2463–2485, doi:10.3982/ECTA6995, Section 6, equations (3)–(5), Proposition 2 and its proof (pp. 2472–2475).
