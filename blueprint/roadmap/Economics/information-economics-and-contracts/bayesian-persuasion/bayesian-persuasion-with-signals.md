# Bayesian persuasion with signals

The state $\omega$ lies in a nonempty finite set $\Omega$, and the Receiver's action $a$ lies in a compact metric space $A$ with at least two elements. Sender and Receiver share a prior $\mu_0$ in the relative interior of $\Delta(\Omega)$, expressed by $\mu_0(\omega)>0$ for every state. The Receiver has a continuous utility $u(a, \omega)$ and the Sender a continuous utility $v(a, \omega)$, where continuity is in the action for each state. For a belief $\mu \in \Delta(\Omega)$, let $a^*(\mu)$ be the set of actions maximizing $\sum_\omega u(a, \omega)\mu(\omega)$; assume that for any action $a$ there exists a $\mu$ such that $a \in a^*(\mu)$. Let $\hat a(\mu)$ be an element of $a^*(\mu)$ that maximizes $\sum_\omega v(a, \omega)\mu(\omega)$ over $a^*(\mu)$, and

$$
\hat v(\mu) = \sum_{\omega \in \Omega} v(\hat a(\mu), \omega)\, \mu(\omega) .
$$

A _signal_ $\pi$ consists of a finite realization space $S$, represented up to relabeling by $\operatorname{Fin}(n)$, and distributions $\pi(\cdot \mid \omega)$ on $S$, one for each $\omega \in \Omega$. The Sender chooses a signal; the Receiver observes the choice and a realization $s$, forms the posterior $\mu_s$ by Bayes' rule whenever $q(s)=\sum_\omega \pi(s\mid\omega)\mu_0(\omega)>0$, and takes the action $\hat a(\mu_s)$. At null realizations, $\mu_s$ is an arbitrary belief. The _value_ of a signal is the resulting expectation of $v(a, \omega)$, its _gain_ is its value minus $\hat v(\mu_0)$, the Sender _benefits from persuasion_ if some signal has positive gain, and a signal is _optimal_ if no signal has higher value. A signal is _straightforward_ if its realizations admit an injective labeling by actions in $A$ and the Receiver's action after each positive-probability realization equals its label.

A _distribution of posteriors_ is a probability mass function $\tau$ on $\Delta(\Omega)$ with finite support, interpreted as its associated Borel probability measure. A signal _induces_ $\tau$ if the support of $\tau$ is $\{\mu_s : s\in S,\ q(s)>0\}$ and

$$
\tau(\mu) = \sum_{s : \mu_s = \mu} \sum_{\omega} \pi(s \mid \omega)\mu_0(\omega),
$$

and a belief $\mu$ is _induced_ by a signal if the signal induces some $\tau$ with $\tau(\mu) > 0$. A distribution of posteriors is _Bayes-plausible_ if $\sum_\mu \tau(\mu)\,\mu = \mu_0$, with equality in every state coordinate. The _concave closure_ of $\hat v$ is

$$
V(\mu) = \sup\{z : (\mu, z) \in \operatorname{co}(\operatorname{graph} \hat v)\}.
$$

## Expansion

Statement prerequisites:

None: the definition introduces every object it uses.

Proof prerequisites:

None: a definition has no proof.

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section I.A (pp. 2593–2595: the setup, signals, Sender-preferred subgame perfect equilibrium, value, gain, benefit and optimal signals, distributions of posteriors and Bayes plausibility), Section I.B (pp. 2595–2596: $\hat v$, straightforward signals and the concave closure) and footnote 4 (finite support). The assumption on actions is stated on p. 2594 as "for any action a there exists a μ such that a ∈ a*(μ)".
