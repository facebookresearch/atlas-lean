# The Sender's worst action is induced only with certainty

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), a distribution of posteriors $\tau$ is *induced by an optimal signal* if some optimal signal induces it; by [the reduction to Bayes-plausible distributions](signals-reduce-to-bayes-plausible-distributions-of-posteriors.md) and [the existence of an optimal signal](an-optimal-signal-exists.md) such a $\tau$ is Bayes-plausible with $\sum_\mu \tau(\mu)\hat v(\mu) = V(\mu_0)$, and conversely every such $\tau$ is induced by an optimal signal. Suppose some action $\underline a$ has $v(\underline a, \omega) < v(a, \omega)$ for every $\omega$ and every $a \ne \underline a$. If $\mu$ is in the support of a distribution induced by an optimal signal and $\hat a(\mu) = \underline a$, then $\mu(\omega) = 0$ for every state $\omega$ with $\arg\max_a u(a, \omega) \ne \{\underline a\}$.

## Proof sketch

Suppose $\mu(\omega') > 0$ for such a state $\omega'$. At the point mass $\delta_{\omega'}$ some action other than $\underline a$ is optimal for the Receiver, and Sender-preferred selection picks one, so $\hat v(\delta_{\omega'}) > v(\underline a, \omega')$; then $\mu \ne \delta_{\omega'}$, and $\mu = \mu(\omega')\delta_{\omega'} + (1 - \mu(\omega'))\mu''$ with $\mu''$ the belief conditional on $\omega \ne \omega'$. Since $\underline a$ is the Sender's worst action in every state, $\hat v(\mu'') \ge \sum_\omega v(\underline a, \omega)\mu''(\omega)$. So

$$
\mu(\omega')\hat v(\delta_{\omega'}) + (1 - \mu(\omega'))\hat v(\mu'') > \sum_\omega v(\underline a, \omega)\mu(\omega) = \hat v(\mu),
$$

and splitting the mass at $\mu$ accordingly gives a Bayes-plausible distribution with higher value, contradicting optimality.

## Depends on

- [Bayesian persuasion with signals](bayesian-persuasion-with-signals.md)

## Proof depends on

- [An optimal signal exists](an-optimal-signal-exists.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section III, the definitions of a worst action and of certainty (p. 2603) and Proposition 4 (p. 2603), with its proof in Appendix D (p. 2612).
