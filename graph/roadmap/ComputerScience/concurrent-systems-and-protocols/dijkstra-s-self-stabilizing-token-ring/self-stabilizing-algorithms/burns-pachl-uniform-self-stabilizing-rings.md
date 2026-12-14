# Burns–Pachl uniform self-stabilizing rings of prime size

Dijkstra showed that a self-stabilizing ring of composite size under a central daemon needs a distinguished processor. Burns and Pachl show that for every prime ring size n there is a self-stabilizing token ring in which all processors run the same protocol, with Θ(n²) states per processor, reducible to Θ(n²/ln n).

**Theorem (Burns and Pachl, 1989).** Consider an oriented ring of $n \ge 2$ processors $P_0, \dots, P_{n-1}$ (indices modulo $n$) in which every processor can read its own state and the states of its predecessor and its successor, and every processor runs a protocol given by guarded moves: a processor is *privileged* in a configuration if one of its guards, a Boolean function of these three states, holds. A *central daemon* repeatedly selects one privileged processor, adversarially and with no fairness requirement, and that processor makes a move. A protocol is *uniform* if all processors run the same protocol, with no distinguished processor. A set of *legitimate* configurations must satisfy: (closure) every move from a legitimate configuration leads to a legitimate configuration; (unique privilege) in every legitimate configuration exactly one processor is privileged; (circulation) in every execution from a legitimate configuration every processor is privileged, and moves, infinitely often. The protocol is *self-stabilizing* if every execution from every configuration reaches a legitimate configuration. Then, if $n$ is prime, there is a uniform self-stabilizing protocol on the ring of size $n$ with $\Theta(n^2)$ states per processor, and a modified uniform protocol with $\Theta(n^2/\ln n)$ states per processor. For composite $n$ no uniform self-stabilizing protocol exists in this model (Dijkstra's observation, recalled by the source).

## Expansion

For composite $n = pq$ with $1 < p < n$, the impossibility uses a daemon cycle that preserves symmetry: start from any configuration that is invariant under rotation by $p$ positions, for example a constant one. If no processor is privileged, the configuration is a deadlock and not legitimate. Otherwise, whenever the daemon moves a privileged processor $P_i$, it then moves $P_{i+p}, P_{i+2p}, \dots$ in turn, each of which is still privileged (for $p \ge 2$ a move changes only the mover's state, which none of $P_{i+p}, P_{i+2p}, \dots$ reads) and makes the same move by uniformity and by the rotational symmetry of the configuration, which the round restores. The symmetric configurations reached have at least $q \ge 2$ privileged processors, so no legitimate configuration is ever reached. For prime $n$ every nontrivial rotation generates the whole rotation group, so the only configurations invariant under a nontrivial rotation are the constant ones, which the protocol can treat explicitly; the paper presents an explicit protocol for prime $n$ and proves closure, unique privilege, circulation and convergence under every daemon schedule. The reduction to $\Theta(n^2/\ln n)$ states is a modification of the basic protocol.

Key unstated prerequisites needed before this node is ready for formalization:

- Oriented rings with neighbour reads, guarded moves and an unfair central daemon.
- Legitimate configurations with closure, unique privilege and circulation.
- The symmetry-preserving daemon cycle for composite ring sizes.
- Rotations of $\mathbb{Z}/n$ for prime $n$ and the explicit uniform protocol.

## Depends on

- [Self-stabilization](../../local-distributed-algorithms/self-stabilization.md)
- [Dijkstra's token ring](../privileged.md)
- [Legitimate configurations of the token ring](../legit.md)

## Proof depends on

- [Self-stabilization](../../local-distributed-algorithms/self-stabilization.md)
- [Dijkstra's token ring](../privileged.md)
- [Legitimate configurations of the token ring](../legit.md)
- [Self-stabilization of Dijkstra's token ring](../../local-distributed-algorithms/self-stabilization-of-dijkstra-s-k-state-token.md)
- [No deterministic leader election on an anonymous ring](../../leader-election-on-anonymous-rings/no-leader-election.md)

## Sources

- James E. Burns and Jan K. Pachl, "Uniform self-stabilizing rings", *ACM Transactions on Programming Languages and Systems* 11(2), 1989, pp. 330–344, [https://doi.org/10.1145/63264.63403](https://doi.org/10.1145/63264.63403) (main theorem, stated in the abstract).
- James E. Burns and Jan K. Pachl, "Uniform self-stabilizing rings", *VLSI Algorithms and Architectures (AWOC 1988)*, Lecture Notes in Computer Science, 1988, pp. 391–400, [https://doi.org/10.1007/bfb0040406](https://doi.org/10.1007/bfb0040406) (preliminary version).
