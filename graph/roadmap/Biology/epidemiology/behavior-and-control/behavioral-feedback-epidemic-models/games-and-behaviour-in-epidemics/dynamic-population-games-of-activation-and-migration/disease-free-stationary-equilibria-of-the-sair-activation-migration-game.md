# Disease-free stationary equilibria of the SAIR activation–migration game

**Game.** Agents have infection states $s \in \{\mathtt S, \mathtt A, \mathtt I, \mathtt R, \mathtt U\}$ (susceptible, asymptomatic infected, symptomatic infected, knowingly recovered, unknowingly recovered; $\mathtt R$ and $\mathtt U$ are immune) and zones $z \in \{1,\dots,Z\}$. Each day an agent in $(s,z)$ chooses an activation degree $a \in \{0,1,\dots,a_{\max}\}$ (number of contacts) and a destination zone $\tilde z$. A policy $\pi[a,\tilde z \mid s,z]$ (common to all agents, identical for $\mathtt S, \mathtt A, \mathtt U$ who have never shown symptoms) and the state distribution $d$ form the social state $(\pi,d)$.

**Transitions (the source's Sec. II.C).** The social state induces the Markov transition matrix

$$P[s^+,z^+ \mid s,z](\pi,d) = \sum_{a,\tilde z}\pi[a,\tilde z \mid s,z]\,p[s^+,z^+ \mid s,z,a,\tilde z](\pi,d), \qquad p[s^+,z^+ \mid s,z,a,\tilde z](\pi,d) = \mathbb P[s^+ \mid s,z,a](\pi,d)\,\mathbf 1_{\{z^+ = \tilde z\}}.$$

With the masses of activity $e_z(\pi,d) = \sum_s d[s,z]\sum_{a,\tilde z}a\,\pi[a,\tilde z \mid s,z]$, $e^{\mathtt A}_z(\pi,d) = d[\mathtt A,z]\sum_{a,\tilde z}a\,\pi[a,\tilde z \mid \mathtt A,z]$, $e^{\mathtt I}_z(\pi,d) = d[\mathtt I,z]\sum_{a,\tilde z}a\,\pi[a,\tilde z \mid \mathtt I,z]$, a constant $\epsilon > 0$ of fictitious activity, $\gamma^{\mathtt A}_z = e^{\mathtt A}_z/(e_z + \epsilon)$ and $\gamma^{\mathtt I}_z = e^{\mathtt I}_z/(e_z + \epsilon)$, a susceptible agent with activation degree $a$ stays susceptible with probability $\mathbb P[\mathtt S \mid \mathtt S,z,a] = (1 - \beta_{\mathtt A}\gamma^{\mathtt A}_z - \beta_{\mathtt I}\gamma^{\mathtt I}_z)^a$ and otherwise becomes $\mathtt A$, where $\beta_{\mathtt A}, \beta_{\mathtt I} \in [0,1]$ are the per-contact infection probabilities from asymptomatic and symptomatic contacts. The other transitions do not depend on $(z,a,\pi,d)$: $\mathbb P[\mathtt I \mid \mathtt A] = \delta^{\mathtt I}_{\mathtt A} \in (0,1]$, $\mathbb P[\mathtt U \mid \mathtt A] = \delta^{\mathtt U}_{\mathtt A} \in [0,1]$, $\mathbb P[\mathtt A \mid \mathtt A] = 1 - \delta^{\mathtt I}_{\mathtt A} - \delta^{\mathtt U}_{\mathtt A}$ with $\delta^{\mathtt I}_{\mathtt A} + \delta^{\mathtt U}_{\mathtt A} \le 1$, $\mathbb P[\mathtt R \mid \mathtt I] = \delta^{\mathtt R}_{\mathtt I} \in (0,1]$, $\mathbb P[\mathtt I \mid \mathtt I] = 1 - \delta^{\mathtt R}_{\mathtt I}$, $\mathbb P[\mathtt R \mid \mathtt U] = \delta^{\mathtt R}_{\mathtt U} \in [0,1]$, $\mathbb P[\mathtt U \mid \mathtt U] = 1 - \delta^{\mathtt R}_{\mathtt U}$ and $\mathbb P[\mathtt R \mid \mathtt R] = 1$.

**Rewards and equilibrium (the source's Sec. II.D for the rewards).** Immediate rewards are

$$r[s,z,a,\tilde z] = r_{\rm act}[s,z,a] - c_{\rm mig}\mathbf 1_{\{\tilde z \ne z\}} - c_{\rm dis}\mathbf 1_{\{s = \mathtt I\}}, \qquad r_{\rm act}[s,z,a] = o[a] - c[s,z,a],$$

with social benefit $o$ non-decreasing, $o[0] = 0$, and lockdown costs $c$ non-decreasing in $a$ and ordered $c[\mathtt I,\cdot] \ge c[\mathtt S,\cdot] = c[\mathtt A,\cdot] = c[\mathtt U,\cdot] \ge c[\mathtt R,\cdot]$. Agents evaluate actions with discount factor $\alpha \in (0,1)$: with $R[s,z](\pi) = \sum_{a,\tilde z}\pi[a,\tilde z \mid s,z]\,r[s,z,a,\tilde z]$ and the value $V(\pi,d) = (I - \alpha P(\pi,d))^{-1}R(\pi)$ (the source's (6)), the single-stage deviation reward is (the source's (7))

$$Q[s,z,a,\tilde z](\pi,d) = r[s,z,a,\tilde z] + \alpha\sum_{s^+,z^+}p[s^+,z^+ \mid s,z,a,\tilde z](\pi,d)\,V[s^+,z^+](\pi,d),$$

and the best response is the set (the source's (8))

$$B_{s,z}(\pi,d) = \Big\{\sigma \in \Delta(\mathcal A \times \mathcal Z) : \sum_{a,\tilde z}\big(\sigma[a,\tilde z] - \sigma'[a,\tilde z]\big)\,Q[s,z,a,\tilde z](\pi,d) \ge 0\ \ \forall\,\sigma' \in \Delta(\mathcal A \times \mathcal Z)\Big\},$$

with $\mathcal A = \{0,\dots,a_{\max}\}$ and $\mathcal Z = \{1,\dots,Z\}$. A **stationary equilibrium** is $(\pi^*,d^*)$ with $\pi^*[\cdot \mid s,z] \in B_{s,z}(\pi^*,d^*)$ for all $(s,z)$ and $d^* = d^*P(\pi^*,d^*)$. If the policy is not required to be identical for $\mathtt S, \mathtt A, \mathtt U$, a stationary equilibrium always exists.

**Proposition.** Let $r^*_{\rm act}[s,z] = \max_a r_{\rm act}[s,z,a]$ with maximizers $\mathcal A^*_{s,z}$, $\bar r_{\rm act}[s] = \max_z r^*_{\rm act}[s,z]$, $\bar{\mathcal Z}_s = \arg\max_z r^*_{\rm act}[s,z]$, and

$$\mathcal Z^0_s = \Big\{z : \bar r_{\rm act}[s] - r^*_{\rm act}[s,z] > \frac{1-\alpha}{\alpha}\,c_{\rm mig}\Big\}.$$

Assume the transition probability $\delta^{\mathtt R}_{\mathtt U}$ from unknowingly to knowingly recovered is positive and $\alpha, c_{\rm mig} > 0$. Then every social state $(\pi^*,d^*)$ such that

- $d^*[\mathtt A,z] = d^*[\mathtt I,z] = d^*[\mathtt U,z] = 0$ for all $z$ (no infection, all unaware recoveries resolved),
- $d^*[s,z] = 0$ for $z \in \mathcal Z^0_s$,
- agents only use activation levels in $\mathcal A^*_{s,z}$,
- agents in a zone of $\mathcal Z^0_s$ migrate to a zone in $\bar{\mathcal Z}_s$, and agents in other zones stay,

satisfies $d^* = d^*P(\pi^*,d^*)$, and $\pi^*[\cdot \mid s,z] \in B_{s,z}(\pi^*,d^*)$ for $s \in \{\mathtt S, \mathtt R\}$ and every zone $z$.

## Remarks

The source's Theorem 1 states that a stationary equilibrium of its game, whose policies are identical for $\mathtt S, \mathtt A, \mathtt U$ (Sec. II.B), always exists. For the proof it refers to the existence theorem for dynamic population games, whose policies are arbitrary in each state, and notes that this theorem needs the transition and reward functions to be continuous in the social state, which it states is satisfied in its model (Sec. III). With policies identical for $\mathtt S, \mathtt A, \mathtt U$ this claim fails; see the Expansion.

The source's Proposition 1 states that every such social state is a stationary equilibrium, and the source remarks that it shows how stationary equilibria can be computed without solving a fixed-point problem. Its proof (Appendix) argues for the agents in $\mathtt S$ and $\mathtt R$, whose infection states do not change at such a distribution: there, it says, the extended SAIR model allows no move from one compartment to another. For the agents in $\mathtt A$, $\mathtt I$ and $\mathtt U$ this claim fails; see the Expansion.

The source does not state $\delta^{\mathtt I}_{\mathtt A} + \delta^{\mathtt U}_{\mathtt A} \le 1$; it presupposes it, since it gives $1 - \delta^{\mathtt I}_{\mathtt A} - \delta^{\mathtt U}_{\mathtt A}$ as the probability $\mathbb P[s^+ = \mathtt A \mid s = \mathtt A, z, a]$ (Sec. II.C).

## Expansion

With no infected agents, infection probabilities vanish and the value of each state decouples into immediate activation reward plus continuation. For an agent in $\mathtt S$ or $\mathtt R$, whose infection state does not change, staying forever in zone $z$ is worth $r^*_{\rm act}[s,z]/(1-\alpha)$, while paying $c_{\rm mig}$ once and moving to a best zone yields $-c_{\rm mig} + \alpha\,\bar r_{\rm act}[s]/(1-\alpha)$ plus today's reward; comparing gives the threshold defining $\mathcal Z^0_s$. Stationarity of $d^*$ holds because nobody remains in zones of $\mathcal Z^0_s$ and the infection states are absorbing in the disease-free set. Existence of stationary equilibria in general is the existence theorem for dynamic population games, a fixed-point argument on the compact convex set of social states.

The following is derived here, not stated in the source. With policies identical for $\mathtt S, \mathtt A, \mathtt U$ a stationary equilibrium need not exist: with two zones, $a_{\max} = 0$, $o = 0$, $c[\mathtt I,1,0] = 10$ and every other lockdown cost $0$, $\delta^{\mathtt I}_{\mathtt A} = \delta^{\mathtt R}_{\mathtt I} = \delta^{\mathtt R}_{\mathtt U} = 1$, $\delta^{\mathtt U}_{\mathtt A} = 0$, $c_{\rm mig} = 1$, $c_{\rm dis} = 0$ and $\alpha = 1/4$, at every social state every best response in $(\mathtt A,1)$ moves to zone $2$ and every best response in $(\mathtt U,1)$ stays. The prescribed migration need not be a best response in $\mathtt A$, $\mathtt I$ or $\mathtt U$. With two zones, $a_{\max} = 0$, $o = 0$, $c[\mathtt I,1,0] = 2$ and every other lockdown cost $0$, $\delta^{\mathtt I}_{\mathtt A} = \delta^{\mathtt R}_{\mathtt I} = \delta^{\mathtt R}_{\mathtt U} = 1$, $\delta^{\mathtt U}_{\mathtt A} = 0$, $c_{\rm mig} = 1$, $c_{\rm dis} = 0$ and $\alpha = 1/2$, so that $\mathcal Z^0_{\mathtt I} = \{1\}$, the point mass at $(\mathtt S,1)$, with symptomatic agents in zone $1$ moving to zone $2$ and all other agents staying, meets the conditions above; but in $(\mathtt I,1)$ staying earns $-2$ and moving earns $-3$, and in $(\mathtt A,1)$, where the prescription is to stay, staying earns $-3/2$ and moving earns $-1$. With two zones, $a_{\max} = 1$, $o[a] = a$, $c[s,1,a] = 0$ and $c[s,2,a] = 3a$ for $s \in \{\mathtt S, \mathtt A, \mathtt U\}$, $c[\mathtt I,z,a] = 3a$, $c[\mathtt R,z,a] = 0$, $\delta^{\mathtt I}_{\mathtt A} = \delta^{\mathtt R}_{\mathtt I} = \delta^{\mathtt R}_{\mathtt U} = 1$, $\delta^{\mathtt U}_{\mathtt A} = 0$, $c_{\rm mig} = 1/2$, $c_{\rm dis} = 10$, $\alpha = 9/10$, $\beta_{\mathtt A} = \beta_{\mathtt I} = 1/5$ and $\epsilon = 1/100$, so that $\mathcal Z^0_{\mathtt U} = \{2\}$, the distribution with mass $3/4$ at $(\mathtt S,1)$ and $1/8$ at each of $(\mathtt R,1)$ and $(\mathtt R,2)$, with every agent following the prescription, meets the conditions above with a policy identical for $\mathtt S, \mathtt A, \mathtt U$; but in $(\mathtt U,2)$ moving to zone $1$ with $a = 0$ earns $17/2$ and staying with $a = 0$ earns $9$.

## Sources

- Ezzat Elokda, Saverio Bolognani, Ashish R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", in 2021 60th IEEE Conference on Decision and Control (CDC) (2021), 2085–2091, <https://doi.org/10.1109/cdc45484.2021.9683739>. Published version of arXiv:2109.03182, cited next; locators there refer to the arXiv version.
- Ezzat Elokda, Saverio Bolognani, Ashish R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv (2021). Sec. II.A–II.C (states, the policy identical for $\mathtt S, \mathtt A, \mathtt U$, transition probabilities), Sec. II.D (rewards, (5), the assumptions on $o$ and $c$), Sec. II.E ((6), (7)), Sec. III (Definitions 1 and 2, Theorem 1 and the paragraph after it, Proposition 1 and the remark after it) and the Appendix (proof of Proposition 1). <https://doi.org/10.48550/arXiv.2109.03182>
- Ezzat Elokda, Saverio Bolognani, Andrea Censi, Florian Dörfler, Emilio Frazzoli, "Dynamic Population Games: A Tractable Intersection of Mean-Field Games and Population Games", IEEE Control Systems Letters 8 (2024), Section II.A (a policy is any map from states to distributions over actions) and Section IV, Assumption 1 and Proposition 1 (a stationary Nash equilibrium exists when the transition and payoff functions are continuous in the mean field), <https://doi.org/10.1109/LCSYS.2024.3406947>.
