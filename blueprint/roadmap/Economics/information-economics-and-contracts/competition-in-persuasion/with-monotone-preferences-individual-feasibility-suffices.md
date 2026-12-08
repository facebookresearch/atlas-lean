# With monotone preferences individual feasibility suffices

In [competition in persuasion](senders-competing-to-persuade-and-blackwell-connected-environments.md), call preferences *monotone* if for each sender $i$ either $v_i(\tau) \ge v_i(\tau')$ for all $\tau \succeq \tau'$, or $v_i(\tau) \le v_i(\tau')$ for all $\tau \succeq \tau'$. Suppose $n \ge 2$. Then the collusive outcome is not strictly more informative than any equilibrium outcome, for all monotone preferences with a unique collusive outcome, if and only if for every feasible outcome $\tau$ and every sender $i$ some $\pi \in \Pi_i$ has $\langle \pi \rangle \succeq \tau$.

## Proof sketch

*If.* Let $\pi^\ast$ be an equilibrium with $\tau^c \succ \langle \pi^\ast \rangle$ for the collusive outcome $\tau^c$. By uniqueness some $i$ has $v_i(\tau^c) > v_i(\langle \pi^\ast \rangle)$, so $v_i$ is not of the second (decreasing) kind and therefore increases with informativeness. Some $\pi \in \Pi_i$ has $\langle \pi \rangle \succeq \tau^c$, and deviating to it yields

$$
\langle \pi^\ast_{-i} \cup \pi \rangle \succeq \langle \pi \rangle \succeq \tau^c,
$$

so $v_i$ of the deviation is at least $v_i(\tau^c) > v_i(\langle \pi^\ast \rangle)$, a profitable deviation. The proof above covers the "if" part.

## Depends on

- [Senders competing to persuade and Blackwell-connected environments](senders-competing-to-persuade-and-blackwell-connected-environments.md)

## Proof depends on

None.

## Sources

- M. Gentzkow and E. Kamenica, "Competition in persuasion", *The Review of Economic Studies* 84(1) (2017), 300–322, <https://doi.org/10.1093/restud/rdw052>: Section 7.2, Proposition 9 (p. 316). This page reads "more informative" in Proposition 9 as strict, as in Proposition 1.
