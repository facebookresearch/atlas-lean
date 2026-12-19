# Gentzkow–Kamenica posterior-mean persuasion via convex order

When payoffs depend on the posterior mean, the inducible distributions of posterior means are exactly the mean-preserving contractions of the prior, so persuasion reduces to choosing a convex function between two explicit bounds.

**Setting.** The posterior-mean persuasion problem with prior $F$ on $[0,1]$, mean $m_0$, and integrated CDFs $c_H(x)=\int_0^xH(t)\,dt$.

**Theorem (Gentzkow and Kamenica 2016).** A CDF $G$ on $[0,1]$ is induced by some signal if and only if $F$ is a mean-preserving spread of $G$:

$$
c_G(x)\le c_F(x)\ \text{ for all }x\in[0,1],\qquad c_G(1)=c_F(1).
$$

Consequently the feasible $c_G$ are exactly the convex functions $c$ with

$$
\max\{0,x-m_0\}\le c(x)\le c_F(x),\qquad x\in[0,1],
$$

and the sender maximizes $\int_0^1u\,dG$ over such $c=c_G$.

## Expansion

- Necessity: the posterior mean is a conditional expectation of $\omega$, so Jensen's inequality for $(\omega-x)^+$ gives $c_G\le c_F$ with equal means.
- Sufficiency: by Strassen's theorem a mean-preserving spread admits a martingale coupling, whose conditional law defines the signal.
- The lower bound is $c_{\delta_{m_0}}$, and every convex $c$ between the bounds with the right endpoint values is an integrated CDF.

## Depends on

- [Posterior-mean persuasion problem](posterior-mean-persuasion-problem.md)

## Proof depends on

- [Signals reduce to Bayes-plausible distributions of posteriors](../../bayesian-persuasion/signals-reduce-to-bayes-plausible-distributions-of-posteriors.md)

## Sources

- [Gentzkow, M. and Kamenica, E. (2016). A Rothschild-Stiglitz Approach to Bayesian Persuasion. American Economic Review 106, 597–601](https://doi.org/10.1257/aer.p20161049)
