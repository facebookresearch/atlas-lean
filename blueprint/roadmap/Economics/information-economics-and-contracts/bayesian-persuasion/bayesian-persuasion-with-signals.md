# Bayesian persuasion with signals

The state $\omega$ lies in a finite set $\Omega$, and the Receiver's action $a$ lies in a compact metric space $A$ with at least two elements. Sender and Receiver share a prior $\mu_0$ in the interior of $\Delta(\Omega)$. The Receiver has a continuous utility $u(a, \omega)$ and the Sender a continuous utility $v(a, \omega)$. For a belief $\mu \in \Delta(\Omega)$, let $a^*(\mu)$ be the set of actions maximizing $\sum_\omega u(a, \omega)\mu(\omega)$; assume that for any action $a$ there exists a $\mu$ such that $a \in a^*(\mu)$. Let $\hat a(\mu)$ be an element of $a^*(\mu)$ that maximizes $\sum_\omega v(a, \omega)\mu(\omega)$ over $a^*(\mu)$, and

$$
\hat v(\mu) = \sum_{\omega \in \Omega} v(\hat a(\mu), \omega)\, \mu(\omega) .
$$

A *signal* $\pi$ consists of a finite realization space $S$ and distributions $\pi(\cdot \mid \omega)$ on $S$, one for each $\omega \in \Omega$. The Sender chooses a signal; the Receiver observes the choice and a realization $s$, forms the posterior $\mu_s$ by Bayes' rule, and takes the action $\hat a(\mu_s)$. The *value* of a signal is the resulting expectation of $v(a, \omega)$, its *gain* is its value minus $\hat v(\mu_0)$, the Sender *benefits from persuasion* if some signal has positive gain, and a signal is *optimal* if no signal has higher value. A signal is *straightforward* if $S \subseteq A$ and the Receiver's action after each realization equals the realization.

A *distribution of posteriors* is a probability measure $\tau$ on $\Delta(\Omega)$ with finite support. A signal *induces* $\tau$ if the support of $\tau$ is $\{\mu_s\}_{s \in S}$ and

$$
\tau(\mu) = \sum_{s : \mu_s = \mu} \sum_{\omega} \pi(s \mid \omega)\mu_0(\omega),
$$

and a belief $\mu$ is *induced* by a signal if the signal induces some $\tau$ with $\tau(\mu) > 0$. A distribution of posteriors is *Bayes-plausible* if $\sum_\mu \tau(\mu)\,\mu = \mu_0$. The *concave closure* of $\hat v$ is

$$
V(\mu) = \sup\{z : (\mu, z) \in \operatorname{co}(\operatorname{graph} \hat v)\}.
$$

## Depends on

None: the definition introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", *American Economic Review* 101(6) (2011), 2590–2615, <https://doi.org/10.1257/aer.101.6.2590>: Section I.A (pp. 2593–2595: the setup, signals, Sender-preferred subgame perfect equilibrium, value, gain, benefit and optimal signals, distributions of posteriors and Bayes plausibility), Section I.B (pp. 2595–2596: $\hat v$, straightforward signals and the concave closure) and footnote 4 (finite support). The assumption on actions is stated on p. 2594 as "for any action a there exists a μ such that a ∈ a*(μ)".
