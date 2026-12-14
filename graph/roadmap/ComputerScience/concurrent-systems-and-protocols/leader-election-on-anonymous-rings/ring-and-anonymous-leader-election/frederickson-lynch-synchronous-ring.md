# Frederickson–Lynch message bounds for leader election in synchronous rings

In a synchronous ring of n processors with distinct positive integer identifiers that all start in the same round, a leader can be elected with O(n) messages by algorithms that compute with identifier values, while comparison-based algorithms, and algorithms that halt within t rounds over a large enough identifier set, need Ω(n log n) messages.

**Theorem (Frederickson and Lynch, 1987).** Let $n \ge 2$ processors be arranged in a ring and run in synchronous rounds: in every round each processor may send a message to each of its two ring neighbours, which it can distinguish, then receives the messages sent to it in that round and changes state. All processors start in the same round. Each processor starts with a distinct identifier from a set $U$; processors know $n$ only where stated. An algorithm *elects a leader* if in every execution exactly one processor eventually enters a leader state (the other processors need not learn the leader's identifier). Its *message complexity* on rings of size $n$ is the maximum, over all assignments of distinct identifiers from $U$, of the total number of messages sent.

1. (Upper bound.) Let $U = \{1, 2, 3, \dots\}$, with processors able to compute with identifier values. If $n$ is known to all processors, there is an algorithm with message complexity at most $n$, running for $O(n \cdot u_{\min})$ rounds, where $u_{\min}$ is the smallest identifier present (time-slice algorithm). If $n$ is not known, there is an algorithm with message complexity $O(n)$ whose running time is exponential in $u_{\min}$ (variable-speed algorithm).
2. (Comparison lower bound.) For every infinite totally ordered set $U$, every algorithm that uses identifiers only through comparisons $u < v$ has, for every $n \ge 2$, message complexity $\Omega(n \log n)$ on rings of size $n$.
3. (Bounded-time lower bound.) There is a function $f(n, t)$ such that for all $n$ and $t$, every algorithm that always halts within $t$ rounds on rings of size $n$, with identifiers from a set $U$ with $|U| \ge f(n, t)$, has message complexity $\Omega(n \log n)$ on rings of size $n$.

Part 1 places no bound on the running time in terms of $n$ alone, which is why it does not contradict part 3.

## Expansion

The $O(n)$ upper bound with known $n$ divides time into slices of $n$ rounds: in slice $u$, a processor with identifier $u$ that has received no message yet sends its identifier around the ring, and every processor that receives it relays it and never starts its own slice; the smallest identifier is the only one ever forwarded, so exactly $n$ messages are sent. Without knowledge of $n$, identifier $u$ travels at speed $2^{-u}$ (one hop every $2^u$ rounds) and is swallowed by any processor with a smaller identifier; the smallest identifier overtakes the others before they travel far, which bounds the total messages by $O(n)$. The comparison lower bound shows that comparison-based algorithms behave identically on segments of the ring whose identifiers are in the same relative order; on a ring with many order-equivalent segments, every round in which some processor sends a message forces matching messages in all equivalent segments, and summing over rounds gives $\Omega(n \log n)$ messages. The bounded-time bound reduces general algorithms to comparison-based ones: when the identifier set is huge, a Ramsey-type argument finds a large subset of identifiers on which the algorithm's behaviour during its first $t$ rounds depends only on relative order, and $f(n, t)$ is the size this argument needs.

Key unstated prerequisites needed before this node is ready for formalization:

- Synchronous rounds on a ring with simultaneous start and local distinction of the two neighbours.
- The time-slice and variable-speed algorithms and their message counts.
- Order-equivalent segments and the comparison-based message lower bound.
- Ramsey's theorem for reducing time-bounded algorithms to comparison-based behaviour.

## Depends on

None.

## Proof depends on

None.

## Sources

- Greg N. Frederickson and Nancy A. Lynch, "Electing a leader in a synchronous ring", Journal of the ACM 34(1) (1987), 98–115, [https://doi.org/10.1145/7531.7919](https://doi.org/10.1145/7531.7919) (main results, stated in the abstract).
