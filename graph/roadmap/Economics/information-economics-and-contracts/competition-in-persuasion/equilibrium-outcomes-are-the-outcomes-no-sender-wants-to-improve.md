# Equilibrium outcomes are the outcomes no sender wants to improve

In [competition in persuasion](senders-competing-to-persuade-and-blackwell-connected-environments.md), call a feasible outcome $\tau$ *unimprovable* for sender $i$ if $v_i(\tau') \le v_i(\tau)$ for every feasible $\tau' \succeq \tau$, and *maximally informative* if no feasible $\tau'$ has $\tau' \succ \tau$. Suppose each sender has access to the same set of signals, the environment is Blackwell-connected and $n \ge 2$. Then:

1. a feasible outcome is an equilibrium outcome if and only if it is unimprovable for each sender;
2. if moreover preferences are *strictly zero sum* ($\sum_i v_i$ is constant, and for any two distinct feasible outcomes some sender is not indifferent between them), the equilibrium outcomes are exactly the maximally informative outcomes; in particular, if some feasible outcome is more informative than every feasible outcome, it is the unique equilibrium outcome.

## Proof

For 1, if $\langle \pi \rangle = \tau$ is an equilibrium outcome and $\tau' \succeq \tau$ is feasible, then $\tau' \succeq \langle \pi_{-i} \rangle$ and Blackwell-connectedness lets $i$ deviate to $\tau'$, so $v_i(\tau') \le v_i(\tau)$. Conversely, if $\tau$ is unimprovable for each sender, then by [the model page](senders-competing-to-persuade-and-blackwell-connected-environments.md) $\tau = \langle \pi_0 \rangle$ for a single signal $\pi_0 \in \Pi_1 = \dots = \Pi_n$; in the profile in which every sender plays $\pi_0$, a deviation by $i$ to $\pi_i'$ leaves $\pi_0$ among the observed signals (as $n \ge 2$) and so yields $\langle \{\pi_0, \pi_i'\} \rangle \succeq \tau$, which $i$ does not prefer to $\tau$.

For 2, if $\tau$ is an equilibrium outcome and a feasible $\tau' \succ \tau$ existed, part 1 would give $v_i(\tau') \le v_i(\tau)$ for all $i$, and constancy of the sum would force equality for all $i$, contradicting strict zero sum. Conversely, a maximally informative $\tau$ has no feasible $\tau' \succeq \tau$ other than itself, so it is unimprovable for everyone and is an equilibrium outcome by part 1.

## Depends on

- [Senders competing to persuade and Blackwell-connected environments](senders-competing-to-persuade-and-blackwell-connected-environments.md)

## Proof depends on

- [Senders competing to persuade and Blackwell-connected environments](senders-competing-to-persuade-and-blackwell-connected-environments.md)

## Sources

- M. Gentzkow and E. Kamenica, "Competition in persuasion", *The Review of Economic Studies* 84(1) (2017), 300–322, <https://doi.org/10.1093/restud/rdw052>: Section 5.1, Proposition 2, and Section 6.2, Proposition 6, with arguments that this page follows.
