# CALM theorem for relational transducer networks

A database query can be distributedly computed by a coordination-free relational transducer network if and only if it can be computed by an oblivious transducer network, and if and only if the query is monotone with respect to instance inclusion.

Let $Q$ be a $k$-ary generic database query mapping finite instances over $\mathcal{S}_{\mathrm{in}}$ to $k$-ary relations over the active domain $\mathrm{adom}(I)$. Recall that $Q$ is *monotone* if $I \subseteq J$ implies $Q(I) \subseteq Q(J)$ for all finite instances $I, J$.

**Theorem (CALM Theorem for Relational Transducer Networks — Ameloot, Neven, and Van den Bussche).** In the [relational transducer network model](relational-transducer-networks-and-coordination-free-computability.md):

1. **General equivalence (abstract transducers).** The following three statements are equivalent for any query $Q$: (a) $Q$ is distributedly computed by a coordination-free abstract transducer; (b) $Q$ is distributedly computed by an oblivious abstract transducer; (c) $Q$ is monotone.
2. **Language-parameterized equivalences.** For FO-transducers, coordination-free computability and oblivious computability coincide with monotone queries expressible in the language `while`. For nonrecursive-Datalog transducers (inflationary, without negation), coordination-free computability and oblivious computability coincide with expressibility in Datalog.

Consequently, non-monotone queries (such as set difference or emptiness testing) strictly require inter-node coordination.

## Proof sketch

- **(c) $\Rightarrow$ (b).** Every node broadcasts its local input tuples to neighbors and forwards newly seen tuples so every node's accumulated subset $S_v \subseteq I$ grows monotonically toward $I$ (by connectivity of $\mathcal{N}$). Because $Q$ is monotone, evaluating $Q(S_v)$ continuously emits only tuples in $Q(S_v) \subseteq Q(I)$ (never retracting outputs), and once $S_v = I$ every tuple of $Q(I)$ is emitted. This protocol uses neither $\mathrm{Id}$ nor $\mathrm{All}$, so it is oblivious.
- **(b) $\Rightarrow$ (a).** On any network $\mathcal{N}$ and input $I$, take the replicated horizontal partition placing the entire instance $I$ at every node. Because an oblivious transducer cannot distinguish $\mathcal{N}$ from a one-node network without receiving messages, heartbeat transitions alone suffice to reach quiescence and output $Q(I)$.
- **(a) $\Rightarrow$ (c).** Suppose a coordination-free transducer $\Pi$ computes $Q$, let $I \subseteq J$, and let $t \in Q(I)$. Fix a connected network $\mathcal{N}$ with at least two nodes. By coordination-freeness on $I$, some horizontal partition $H$ of $I$ admits a heartbeat-only partial run emitting $t$ at some node $v$. Pick another node $v' \ne v$ and define a partition $H'$ of $J$ by $H'(v) = H(v)$ and $H'(v') = H(v') \cup (J \setminus I)$. The same heartbeat-only prefix at $v$ is valid on $H'$ and already emits $t$; extending it to a fair run yields output containing $t$. By consistency and network-topology independence, $t \in Q(J)$.

## Depends on

- [Relational transducer networks and coordination-free computability](relational-transducer-networks-and-coordination-free-computability.md)

## Proof depends on

- [Relational transducer networks and coordination-free computability](relational-transducer-networks-and-coordination-free-computability.md)

## Sources

- T. J. Ameloot, F. Neven and J. Van den Bussche, "Relational Transducers for Declarative Networking", *Journal of the ACM* 60(2):Article 15, 2013, [doi:10.1145/2450142.2450151](https://doi.org/10.1145/2450142.2450151), Sections 4–6 (extended abstract [arXiv:1012.2858](https://arxiv.org/abs/1012.2858), Theorem 6, Proposition 11, Theorem 12, Corollaries 13 and 14).
- J. M. Hellerstein and P. Alvaro, "Keeping CALM: When Distributed Consistency Is Easy", *Communications of the ACM* 63(9):72–81, 2020, [doi:10.1145/3369736](https://doi.org/10.1145/3369736), Section "The CALM Theorem".
