# Competition reveals at least as much as collusion exactly in Blackwell-connected environments

In [competition in persuasion](senders-competing-to-persuade-and-blackwell-connected-environments.md), suppose $n \ge 2$. Then the collusive outcome is not strictly more informative than any equilibrium outcome, regardless of preferences, if and only if the environment is Blackwell-connected. Moreover, if the environment is Blackwell-connected and $\pi, \pi'$ are equilibria with $\langle \pi \rangle \succeq \langle \pi' \rangle$, then $v_i(\langle \pi' \rangle) \ge v_i(\langle \pi \rangle)$ for every sender $i$.

## Proof

*If.* Let $\pi^\ast$ be an equilibrium and suppose the collusive outcome $\tau^c = \langle \pi^c \rangle$ satisfies $\tau^c \succ \langle \pi^\ast \rangle$. As the collusive outcome is unique and differs from $\langle \pi^\ast \rangle$, $\sum_i v_i(\tau^c) > \sum_i v_i(\langle \pi^\ast \rangle)$, so some $i$ has $v_i(\tau^c) > v_i(\langle \pi^\ast \rangle)$. Since

$$
\tau^c \succeq \langle \pi^\ast \rangle \succeq \langle \pi^\ast_{-i} \rangle,
$$

Blackwell-connectedness gives $\pi_i$ with $\langle \pi^\ast_{-i} \cup \pi_i \rangle = \tau^c$, a profitable deviation.

*Only if.* If the environment is not Blackwell-connected, there are $i$, $\pi^c \in \Pi$ and $\pi_{-i}' \in \Pi_{-i}$ with $\langle \pi^c \rangle \succeq \langle \pi_{-i}' \rangle$ such that no $\pi_i$ gives $\langle \pi_{-i}' \cup \pi_i \rangle = \langle \pi^c \rangle$. Let $v_i$ be $1$ at $\langle \pi^c \rangle$ and $0$ elsewhere, and $v_j = 0$ for $j \ne i$; then $\langle \pi^c \rangle$ is the unique collusive outcome. The profile $\pi^\ast$ in which $i$ plays the null signal and the others play $\pi_{-i}'$ is an equilibrium, since no deviation by $i$ reaches $\langle \pi^c \rangle$ and the others are indifferent; and $\langle \pi^\ast \rangle = \langle \pi_{-i}' \rangle$ differs from $\langle \pi^c \rangle$ (otherwise the null signal would reach it), so $\langle \pi^c \rangle \succ \langle \pi^\ast \rangle$.

*Moreover.* Since

$$
\langle \pi \rangle \succeq \langle \pi' \rangle \succeq \langle \pi'_{-i} \rangle,
$$

sender $i$ can deviate from $\pi'$ to an outcome equal to $\langle \pi \rangle$, so $v_i(\langle \pi' \rangle) \ge v_i(\langle \pi \rangle)$ because $\pi'$ is an equilibrium.

## Depends on

- [Senders competing to persuade and Blackwell-connected environments](senders-competing-to-persuade-and-blackwell-connected-environments.md)

## Proof depends on

None: the argument is self-contained.

## Sources

- M. Gentzkow and E. Kamenica, "Competition in persuasion", *The Review of Economic Studies* 84(1) (2017), 300–322, <https://doi.org/10.1093/restud/rdw052>: Section 4.1, Proposition 1 (p. 307), and Section 6, Remark 2, with arguments that this page follows.
