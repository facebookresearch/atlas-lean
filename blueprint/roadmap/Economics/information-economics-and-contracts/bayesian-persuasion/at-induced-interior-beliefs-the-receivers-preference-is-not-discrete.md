# At induced interior beliefs the Receiver's preference is not discrete

In [the model of Bayesian persuasion](bayesian-persuasion-with-signals.md), call an action $a$ *induced-dominant* if $\hat v(\mu) \le \sum_\omega v(a, \omega)\mu(\omega)$ for every belief $\mu$, and say that *Assumption 1* holds if no induced-dominant action $a$ has $\hat v(\mu) = \sum_\omega v(a, \omega)\mu(\omega)$ at some belief $\mu$ with $\hat a(\mu) \ne a$. Suppose Assumption 1 holds and the Sender benefits from persuasion. Then at every interior belief $\mu$ in the support of a distribution induced by an optimal signal, in the sense of [concavity and convexity of the Sender's utility](concavity-and-convexity-determine-the-optimal-disclosure.md), the Receiver's preference is not discrete, in the sense of [the benefit result](benefit-from-shared-information-and-a-discrete-preference.md).

## Proof sketch

*Mixing within the support.* If $\mu_l, \mu_r$ are in the support of an optimal $\tau$ and $\mu_m = \gamma\mu_l + (1 - \gamma)\mu_r$ with $\gamma \in [0, 1]$, then $\hat v(\mu_m) \le \gamma\hat v(\mu_l) + (1 - \gamma)\hat v(\mu_r)$: otherwise moving mass $\varepsilon\tau(\mu_l)$ in total, in the proportions $\gamma$ and $1 - \gamma$, from $\mu_l$ and $\mu_r$ to $\mu_m$ keeps $\tau$ Bayes-plausible and raises its value.

*A discrete preference forces strict dominance.* Let $\mu$ be interior and in the support of an optimal $\tau$, with a discrete preference. If there were information the Sender would share with $\mu$ as the prior, the benefit result with prior $\mu$ would give $V(\mu) > \hat v(\mu)$, contradicting part 1 of [concavity and convexity of the Sender's utility](concavity-and-convexity-determine-the-optimal-disclosure.md). So $\hat a(\mu)$ is induced-dominant, and by Assumption 1 $\hat v(\mu') < \sum_\omega v(\hat a(\mu), \omega)\mu'(\omega)$ whenever $\hat a(\mu') \ne \hat a(\mu)$.

*Contradiction.* Since the Sender benefits, $\tau$ involves two actions: if $\hat a(\mu') = a$ for every $\mu'$ in the support, then $a$ is optimal for the Receiver at each such belief, hence at $\mu_0$, and the value $\sum_\omega v(a, \omega)\mu_0(\omega)$ is at most $\hat v(\mu_0)$. Take $\mu'$ in the support with $\hat a(\mu') \ne \hat a(\mu)$. By discreteness, $\mu_m = \varepsilon\mu' + (1 - \varepsilon)\mu$ has $\hat a(\mu_m) = \hat a(\mu)$ for small $\varepsilon > 0$, so

$$
\hat v(\mu_m) = \varepsilon\sum_\omega v(\hat a(\mu), \omega)\mu'(\omega) + (1 - \varepsilon)\hat v(\mu),
$$

and mixing within the support gives $\sum_\omega v(\hat a(\mu), \omega)\mu'(\omega) \le \hat v(\mu')$, contradicting strict dominance.

## Depends on

- [Concavity and convexity determine the optimal disclosure](concavity-and-convexity-determine-the-optimal-disclosure.md)
- [Benefit from shared information and a discrete preference](benefit-from-shared-information-and-a-discrete-preference.md)

## Proof depends on

- [Concavity and convexity determine the optimal disclosure](concavity-and-convexity-determine-the-optimal-disclosure.md)
- [Benefit from shared information and a discrete preference](benefit-from-shared-information-and-a-discrete-preference.md)

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section III, Assumption 1 and Proposition 5, part (i) (p. 2603), with its proof in Appendix E (p. 2613).
