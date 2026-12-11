# An agent with psychological preferences

The state space $\Theta$ and the action space $A$ are nonempty compact metrizable spaces, and $\Delta \Theta$, the space of Borel probability measures on $\Theta$ with the weak* topology, is again compact and metrizable. The agent has a prior $\mu \in \Delta \Theta$ of full support and a measurable utility $u : A \times \Theta \times \Delta \Theta \to \mathbb{R}$ over outcomes $(a, \theta, \nu)$, where $\nu$ is his posterior belief when he acts; write $u(a, \nu) = \int_\Theta u(a, \theta, \nu)\, d\nu(\theta)$. Each outcome section $\theta \mapsto u(a,\theta,\nu)$ is explicitly assumed to be $\nu$-integrable. Assume either that $u : A \times \Delta \Theta \to \mathbb{R}$ is continuous, or that it is upper semicontinuous and $\Theta$ is finite. The agent's *indirect utility* is $U(\nu) = \max_{a \in A} u(a, \nu)$.

An *information policy* is an element of

$$
\mathcal R(\mu) = \Big\{ p \in \Delta \Delta \Theta : \int_{\Delta \Theta} \nu(\hat\Theta)\, dp(\nu) = \mu(\hat\Theta) \text{ for every Borel } \hat\Theta \subseteq \Theta \Big\},
$$

the distributions of posterior beliefs whose mean is the prior. For $p, q \in \mathcal R(\mu)$, $p$ is *more informative* than $q$, written $p \succeq_B q$, if $p$ is a mean-preserving spread of $q$: there is a measurable $r : \operatorname{supp}(q) \to \Delta \Delta \Theta$ with $r(\cdot \mid t) \in \mathcal R(t)$ for every $t \in \operatorname{supp}(q)$ and $p(S) = \int r(S \mid t)\, dq(t)$ for every Borel $S \subseteq \Delta \Theta$.

All policy expectations below use the extended Lebesgue convention $\int f\,dp = \int f^+\,dp - \int f^-\,dp$ in the extended real numbers, where $f^+ = \max(f,0)$ and $f^- = \max(-f,0)$, allowing negative infinity for upper-bounded payoffs.

The agent is *psychologically information-loving* (respectively *-averse*, *-neutral*) if $\int u(a, \cdot)\, dp \ge \int u(a, \cdot)\, dq$ (respectively $\le$, $=$) for every $a \in A$ and all $p, q \in \mathcal R(\mu)$ with $p \succeq_B q$, and *behaviorally information-loving* (respectively *-averse*, *-neutral*) if the same holds with $U$ in place of $u(a, \cdot)$. A policy $p \in \mathcal R(\mu)$ is *optimal* if $\int U\, dp \ge \int U\, dq$ for every $q \in \mathcal R(\mu)$.

## Expansion

Statement prerequisites:

None: the definition introduces every object it uses.

Proof prerequisites:

None: a definition has no proof.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section I (the environment, footnote 5 on spaces, reduced preferences and the indirect utility, Definition 1 and footnote 9 on the Blackwell order), Section II (Definition 2) and Section III (optimal policies). Read in the published version.
