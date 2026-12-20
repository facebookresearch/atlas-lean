# Decision-estimation coefficient

In decision making with structured observations, for a
real scale parameter $\gamma$ and a class $\mathcal M$ of models, the decision-estimation
coefficient is

$$\mathrm{dec}_\gamma(\mathcal M) = \sup_{\bar M \in \mathrm{co}(\mathcal M)}
  \mathrm{dec}_\gamma(\mathcal M, \bar M),$$

the supremum, over the mixtures $\bar M$ of models in $\mathcal M$, of the decision-estimation
coefficient relative to $\bar M$. The supremum is that of real numbers: it is $0$ when the values
are unbounded above, and when there are no mixtures, as for the empty class.

Here a model $M$ assigns each decision $\pi$ a probability law $M(\pi)$ on pairs of a real reward
and an observation; $\bar M$ is a mixture of models in $\mathcal M$ if
$\bar M(\pi) = \sum_{i=1}^n w_i M_i(\pi)$ for every decision $\pi$, for some models
$M_1, \dots, M_n \in \mathcal M$ and weights $w_i \ge 0$ with $w_1 + \dots + w_n = 1$; and
$\mathrm{dec}_\gamma(\mathcal M, \bar M) = \inf_p \sup_{M \in \mathcal M}
\mathbb{E}_{\pi \sim p}[\sup_{\pi'} f^M(\pi') - f^M(\pi) - \gamma\, D_H^2(M(\pi), \bar M(\pi))]$,
with $p$ ranging over the probability measures on the decisions, $f^M$ the mean reward of $M$,
$\sup_{\pi'} f^M(\pi')$ the supremum of the mean rewards of $M$, $\mathbb{E}_{\pi \sim p}$ the
integral against $p$, and $D_H^2 = 2\, d_{\mathrm{Hell}}^2$ the squared Hellinger distance. There,
a real supremum of values unbounded above, a real infimum of values unbounded below, a supremum
or infimum over an empty index set, and the integral of a function that is not integrable are $0$.
In particular $\mathrm{dec}_\gamma(\mathcal M, \bar M)$ is $0$ for the empty class and when there
are no decisions.

## Sources

- introduced here, for the decision-estimation coefficients of D. J. Foster and A. Rakhlin, "Foundations of reinforcement learning and interactive decision making", lecture notes, arXiv:2312.16730v2: Section 7.3, Eqs. (7.10) and (7.11), which are stated there for $\gamma > 0$ and models whose mean rewards lie in $[0, 1]$, with the mean reward $f^M(\pi_M)$ of an optimal decision $\pi_M$ in place of the supremum of the mean rewards.
