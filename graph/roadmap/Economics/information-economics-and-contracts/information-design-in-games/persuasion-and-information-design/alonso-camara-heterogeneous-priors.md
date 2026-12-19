# Alonso–Câmara persuasion with heterogeneous priors

When sender and receiver hold different but commonly known priors, the receiver's posterior is an explicit transformation of the sender's, so persuasion reduces to concavifying a transformed value function under the sender's prior.

**Setting.** A finite state set $\Theta$, full-support priors $\mu^S$ (sender) and $\mu^R$ (receiver), commonly known. The sender commits to a signal; the receiver chooses an action from a compact metric set at her posterior. Both parties' state-dependent payoffs are continuous in the action, and among receiver best responses the action maximizes the sender's expected payoff under the sender's posterior. Let $v^S(q)$ be the sender's expected payoff, under her own posterior $q$, from the receiver's action at the receiver's posterior.

**Theorem (Alonso and Câmara 2016).** After any signal realization, with likelihood ratios $r_\theta=\mu^R(\theta)/\mu^S(\theta)$, the posteriors satisfy

$$
q^R(\theta)=\frac{q^S(\theta)\,r_\theta}{\sum_{\theta'}q^S(\theta')\,r_{\theta'}},
$$

and the sender's optimal value is $(\mathrm{cav}\,v^S)(\mu^S)$, the concave closure taken over Bayes-plausible distributions of her own posteriors.

**Remark.** Alonso and Câmara show that when $\mu^R\ne\mu^S$ the sender generically benefits from persuasion, in contrast with the common-prior case.

## Expansion

- Bayes' rule under each prior with the same signal likelihoods gives the transformation, whose denominator is positive by full support.
- Any distribution of sender posteriors averaging to $\mu^S$ is induced by a signal, so the common-prior reduction applies with the transformed value function.
- Genericity: disagreement makes $v^S$ fail to be concave at $\mu^S$ for an open dense set of sender payoffs.

## Depends on

- [The value of persuasion is the concave closure at the prior](../../bayesian-persuasion/the-value-of-persuasion-is-the-concave-closure-at-the-prior.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](../../bayesian-persuasion/signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- [Alonso, R. and Câmara, O. (2016). Bayesian persuasion with heterogeneous priors. Journal of Economic Theory 165, 672–706](https://doi.org/10.1016/j.jet.2016.07.006)
