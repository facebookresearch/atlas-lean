# Alonso–Câmara persuading voters

A politician who designs a public signal for voters deciding by a voting rule maximizes the probability that posteriors fall in the union of winning coalitions' approval sets, and optimally leaves a pivotal voter just indifferent.

**Setting.** A finite state set $\Theta$ and a full-support common prior $\mu_0$. Voters $i=1,\dots,n$ get net gain $u_i(\theta)$ from a proposal over the status quo and approve it iff $\sum_\theta\mu(\theta)u_i(\theta)\ge0$ at the public posterior $\mu$. The proposal passes under a $q$-rule if at least $q$ voters approve; the politician gets $1$ if it passes and $0$ otherwise, and commits to a public signal.

**Theorem (Alonso and Câmara 2016).** With $A_i=\{\mu:\sum_\theta\mu(\theta)u_i(\theta)\ge0\}$ and

$$
W=\bigcup_{|C|\ge q}\ \bigcap_{i\in C}A_i,
$$

the maximal passing probability is $(\mathrm{cav}\,\mathbf 1_W)(\mu_0)$. If $\mu_0\notin W$, some optimal signal induces passing posteriors only on the boundary of $W$, where at least one voter of the approving winning coalition is indifferent. The politician gains from persuasion iff $W\ne\emptyset$ and $\mu_0\notin W$.

## Expansion

- Apply the concavification characterization to the indicator of the closed set $W$.
- Move any passing posterior in the interior of $W$ toward the rejection posteriors to raise the passing probability, so optimal passing posteriors lie on the boundary.
- Since $\mu_0$ has full support, any $\mu\in W$ can be paired with a rejection posterior to split $\mu_0$, giving strict gain whenever $W$ is nonempty.

## Depends on

- [The value of persuasion is the concave closure at the prior](../../bayesian-persuasion/the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](../../bayesian-persuasion/signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- [Alonso, R. and Câmara, O. (2016). Persuading Voters. American Economic Review 106, 3590–3605](https://doi.org/10.1257/aer.20140737)
