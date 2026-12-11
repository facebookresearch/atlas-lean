# Sets of equilibrium outcomes are more informative than sets of collusive outcomes

In [competition in persuasion](senders-competing-to-persuade-and-blackwell-connected-environments.md), drop the assumption that the collusive outcome is unique, and suppose any two feasible outcomes are comparable. A set $T$ of outcomes is *strongly more informative* than $T'$ if $\tau \in T$, $\tau' \in T'$ and $\tau' \succeq \tau$ imply $\tau \in T'$ and $\tau' \in T$; it is *weakly more informative* if every element of $T$ has a less informative element in $T'$ and every element of $T'$ has a more informative element in $T$. *Signals are independent* if for every $i$, $\pi_a, \pi_b \in \Pi_i$ and $\pi_{-i} \in \Pi_{-i}$, $\langle \pi_a \rangle \succeq \langle \pi_b \rangle$ if and only if

$$
\langle \pi_{-i} \cup \pi_a \rangle \succeq \langle \pi_{-i} \cup \pi_b \rangle.
$$

An outcome $\tau'$ is an *$i$-feasible deviation* from $\pi$ if $\tau' = \langle \pi_{-i} \cup \pi_i' \rangle$ for some $\pi_i' \in \Pi_i$, and $\Pi$ is *simple* if for every $\pi \in \Pi$ and feasible $\tau' \succeq \langle \pi \rangle$ there is $\pi'$ with $\langle \pi' \rangle = \tau'$ whose $i$-feasible deviations are, for every $i$, $i$-feasible deviations from $\pi$. Then:

1. if each sender has access to the same set of signals and the environment is Blackwell-connected, it is simple;
2. if the environment is Blackwell-connected and simple, the set of equilibrium outcomes is strongly more informative than the set of collusive outcomes;
3. if each sender has access to the same set of signals or signals are independent, the set of equilibrium outcomes is strongly more informative than the set of collusive outcomes, regardless of preferences, if and only if the environment is Blackwell-connected;
4. if each sender has access to the same set of signals, the environment is Blackwell-connected and some feasible outcome is more informative than every feasible outcome, then the set of equilibrium outcomes with senders $J$ is weakly more informative than with senders $J' \subset J$, and the set of equilibrium outcomes at misalignment $b$ is weakly more informative than at $b' < b$, with misalignment as in [more senders and less aligned preferences](more-senders-and-less-aligned-preferences-reveal-more-information.md).

## Proof sketch

For 1, given $\pi$ and feasible $\tau' \succeq \langle \pi \rangle$, take a single signal $\pi_0$ with $\langle \pi_0 \rangle = \tau'$ ([the model page](senders-competing-to-persuade-and-blackwell-connected-environments.md)) and let every sender play it; with $n \ge 2$, every $i$-feasible deviation $\tau''$ from this profile satisfies

$$
\tau'' \succeq \tau' \succeq \langle \pi \rangle \succeq \langle \pi_{-i} \rangle,
$$

so by Blackwell-connectedness it is $i$-feasible from $\pi$ (for $n = 1$ every environment is simple). For 2, let $\tau^c$ be collusive, $\tau^\ast = \langle \pi^\ast \rangle$ an equilibrium outcome and $\tau^c \succeq \tau^\ast$. Every sender can deviate from $\pi^\ast$ to $\tau^c$, so $v_i(\tau^\ast) \ge v_i(\tau^c)$ for all $i$, and as $\tau^c$ maximizes the sum, $\tau^\ast$ is collusive and $v_i(\tau^\ast) = v_i(\tau^c)$ for all $i$. Simplicity gives $\pi^c$ with $\langle \pi^c \rangle = \tau^c$ whose deviations are deviations from $\pi^\ast$, which give no sender more than $v_i(\tau^\ast) = v_i(\tau^c)$; so $\pi^c$ is an equilibrium. The proof above covers items 1 and 2.

## Depends on

- [Senders competing to persuade and Blackwell-connected environments](senders-competing-to-persuade-and-blackwell-connected-environments.md)
- [More senders and less aligned preferences reveal more information](more-senders-and-less-aligned-preferences-reveal-more-information.md)

## Proof depends on

- [Senders competing to persuade and Blackwell-connected environments](senders-competing-to-persuade-and-blackwell-connected-environments.md)

## Sources

- M. Gentzkow and E. Kamenica, "Competition in persuasion", *The Review of Economic Studies* 84(1) (2017), 300–322, <https://doi.org/10.1093/restud/rdw052>: Section 7.1, the set orders, Propositions 7 and 8, and Appendix A.7 (simple environments and Lemmas 2 and 3), which items 1 and 2 follow. The source proves the "if" part of item 3 for independent signals with Lemma 3 and the "only if" part by a construction.
