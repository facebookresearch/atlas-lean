# Stationary equilibria exist for general policies

This page concerns the SAIR activation–migration game, a dynamic population game in which agents in several zones choose each day how many contacts to make and where to move. It asks whether the game has a stationary equilibrium when the common policy may differ between susceptible, asymptomatic and unknowingly recovered agents.

**Game.** Agents have infection states $s \in \{\mathtt S, \mathtt A, \mathtt I, \mathtt R, \mathtt U\}$ (susceptible, asymptomatic infected, symptomatic infected, knowingly recovered, unknowingly recovered; $\mathtt R$ and $\mathtt U$ are immune) and zones $z \in \mathcal Z = \{1,\dots,Z\}$. Each day an agent in $(s,z)$ chooses an activation degree $a \in \mathcal A = \{0,1,\dots,a_{\max}\}$ (number of contacts) and a destination zone $\tilde z \in \mathcal Z$. For a finite set $X$, $\Delta(X)$ is the set of probability distributions on $X$. A policy $\pi[a,\tilde z \mid s,z]$, the probability that an agent in $(s,z)$ plays $(a,\tilde z)$, is common to all agents; in the source's game it is also identical for $\mathtt S, \mathtt A, \mathtt U$, who have never shown symptoms. The policy and the state distribution $d \in \Delta(\{\mathtt S, \mathtt A, \mathtt I, \mathtt R, \mathtt U\} \times \mathcal Z)$, where $d[s,z]$ is the proportion of agents in infection state $s$ and zone $z$, form the social state $(\pi,d)$.

**Transitions.** The social state induces the Markov transition matrix

$$P[s^+,z^+ \mid s,z](\pi,d) = \sum_{a,\tilde z}\pi[a,\tilde z \mid s,z]\,p[s^+,z^+ \mid s,z,a,\tilde z](\pi,d), \qquad p[s^+,z^+ \mid s,z,a,\tilde z](\pi,d) = \mathbb P[s^+ \mid s,z,a](\pi,d)\,\mathbf 1_{\{z^+ = \tilde z\}},$$

where $\mathbf 1_{\{\cdot\}}$ is $1$ when its condition holds and $0$ otherwise. With the masses of activity $e_z(\pi,d) = \sum_s d[s,z]\sum_{a,\tilde z}a\,\pi[a,\tilde z \mid s,z]$, $e^{\mathtt A}_z(\pi,d) = d[\mathtt A,z]\sum_{a,\tilde z}a\,\pi[a,\tilde z \mid \mathtt A,z]$, $e^{\mathtt I}_z(\pi,d) = d[\mathtt I,z]\sum_{a,\tilde z}a\,\pi[a,\tilde z \mid \mathtt I,z]$, a constant $\epsilon > 0$ of fictitious activity, $\gamma^{\mathtt A}_z = e^{\mathtt A}_z/(e_z + \epsilon)$ and $\gamma^{\mathtt I}_z = e^{\mathtt I}_z/(e_z + \epsilon)$, a susceptible agent with activation degree $a$ stays susceptible with probability $\mathbb P[\mathtt S \mid \mathtt S,z,a] = (1 - \beta_{\mathtt A}\gamma^{\mathtt A}_z - \beta_{\mathtt I}\gamma^{\mathtt I}_z)^a$ and otherwise becomes $\mathtt A$, where $\beta_{\mathtt A}, \beta_{\mathtt I} \in [0,1]$ are the per-contact infection probabilities from asymptomatic and symptomatic contacts. The other transitions do not depend on $(z,a,\pi,d)$: $\mathbb P[\mathtt I \mid \mathtt A] = \delta^{\mathtt I}_{\mathtt A} \in (0,1]$, $\mathbb P[\mathtt U \mid \mathtt A] = \delta^{\mathtt U}_{\mathtt A} \in [0,1]$, $\mathbb P[\mathtt A \mid \mathtt A] = 1 - \delta^{\mathtt I}_{\mathtt A} - \delta^{\mathtt U}_{\mathtt A}$ with $\delta^{\mathtt I}_{\mathtt A} + \delta^{\mathtt U}_{\mathtt A} \le 1$, $\mathbb P[\mathtt R \mid \mathtt I] = \delta^{\mathtt R}_{\mathtt I} \in (0,1]$, $\mathbb P[\mathtt I \mid \mathtt I] = 1 - \delta^{\mathtt R}_{\mathtt I}$, $\mathbb P[\mathtt R \mid \mathtt U] = \delta^{\mathtt R}_{\mathtt U} \in [0,1]$, $\mathbb P[\mathtt U \mid \mathtt U] = 1 - \delta^{\mathtt R}_{\mathtt U}$ and $\mathbb P[\mathtt R \mid \mathtt R] = 1$.

**Rewards and equilibrium.** Immediate rewards are

$$r[s,z,a,\tilde z] = r_{\rm act}[s,z,a] - c_{\rm mig}\mathbf 1_{\{\tilde z \ne z\}} - c_{\rm dis}\mathbf 1_{\{s = \mathtt I\}}, \qquad r_{\rm act}[s,z,a] = o[a] - c[s,z,a],$$

with migration cost $c_{\rm mig} \ge 0$, cost of illness $c_{\rm dis} \ge 0$, social benefit $o$ non-decreasing, $o[0] = 0$, and lockdown costs $c$ non-decreasing in $a$ and ordered $c[\mathtt I,\cdot] \ge c[\mathtt S,\cdot] = c[\mathtt A,\cdot] = c[\mathtt U,\cdot] \ge c[\mathtt R,\cdot]$. Agents evaluate actions with discount factor $\alpha \in (0,1)$: with $R[s,z](\pi) = \sum_{a,\tilde z}\pi[a,\tilde z \mid s,z]\,r[s,z,a,\tilde z]$ and the value $V(\pi,d) = (I - \alpha P(\pi,d))^{-1}R(\pi)$, where $I$ is the identity matrix, the single-stage deviation reward is

$$Q[s,z,a,\tilde z](\pi,d) = r[s,z,a,\tilde z] + \alpha\sum_{s^+,z^+}p[s^+,z^+ \mid s,z,a,\tilde z](\pi,d)\,V[s^+,z^+](\pi,d),$$

and the best response is the set

$$B_{s,z}(\pi,d) = \Big\{\sigma \in \Delta(\mathcal A \times \mathcal Z) : \sum_{a,\tilde z}\big(\sigma[a,\tilde z] - \sigma'[a,\tilde z]\big)\,Q[s,z,a,\tilde z](\pi,d) \ge 0\ \ \forall\,\sigma' \in \Delta(\mathcal A \times \mathcal Z)\Big\}.$$

A **stationary equilibrium** is $(\pi^*,d^*)$ with $\pi^*[\cdot \mid s,z] \in B_{s,z}(\pi^*,d^*)$ for all $(s,z)$ and $d^* = d^*P(\pi^*,d^*)$.

**Theorem.** If the policy is not required to be identical for $\mathtt S, \mathtt A, \mathtt U$, a stationary equilibrium always exists.

## Remarks

The source's Theorem 1 states that a stationary equilibrium of its game, whose policies are identical for $\mathtt S, \mathtt A, \mathtt U$ (Sec. II.B), always exists. For the proof it refers to the existence theorem for dynamic population games, whose policies are arbitrary in each state, and notes that this theorem needs the transition and reward functions to be continuous in the social state, which it states is satisfied in its model (Sec. III). With policies identical for $\mathtt S, \mathtt A, \mathtt U$ this claim fails; see the Expansion.

The source does not state $\delta^{\mathtt I}_{\mathtt A} + \delta^{\mathtt U}_{\mathtt A} \le 1$; it presupposes it, since it gives $1 - \delta^{\mathtt I}_{\mathtt A} - \delta^{\mathtt U}_{\mathtt A}$ as the probability $\mathbb P[s^+ = \mathtt A \mid s = \mathtt A, z, a]$ (Sec. II.C).

## Expansion

Existence of stationary equilibria in general is the existence theorem for dynamic population games, a fixed-point argument on the compact convex set of social states.

The following is derived here, not stated in the source. With policies identical for $\mathtt S, \mathtt A, \mathtt U$ a stationary equilibrium need not exist: with two zones, $a_{\max} = 0$, $o = 0$, $c[\mathtt I,1,0] = 10$ and every other lockdown cost $0$, $\delta^{\mathtt I}_{\mathtt A} = \delta^{\mathtt R}_{\mathtt I} = \delta^{\mathtt R}_{\mathtt U} = 1$, $\delta^{\mathtt U}_{\mathtt A} = 0$, $c_{\rm mig} = 1$, $c_{\rm dis} = 0$ and $\alpha = 1/4$, at every social state every best response in $(\mathtt A,1)$ moves to zone $2$ and every best response in $(\mathtt U,1)$ stays.

## Sources

- Ezzat Elokda, Saverio Bolognani, Ashish R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", in 2021 60th IEEE Conference on Decision and Control (CDC) (2021), 2085–2091, <https://doi.org/10.1109/cdc45484.2021.9683739>. Published version of arXiv:2109.03182, cited next; locators there refer to the arXiv version.
- Ezzat Elokda, Saverio Bolognani, Ashish R. Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk", arXiv (2021). Sec. III (Theorem 1 and the paragraph after it). <https://doi.org/10.48550/arXiv.2109.03182>
- Ezzat Elokda, Saverio Bolognani, Andrea Censi, Florian Dörfler, Emilio Frazzoli, "Dynamic Population Games: A Tractable Intersection of Mean-Field Games and Population Games", IEEE Control Systems Letters 8 (2024), Section IV, Proposition 1, <https://doi.org/10.1109/LCSYS.2024.3406947>.
