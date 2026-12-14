# Pachl–Korach–Rotem lower bounds for distributed maximum-finding on rings

On an asynchronous unidirectional ring of n processes with distinct labels and no knowledge of n, every maximum-finding algorithm sends on average at least n H_n messages over the arrangements of any n labels, each arrangement taken with its worst message delays; bidirectional rings need Ω(n log n).

**Theorem (Pachl, Korach and Rotem, 1984).** Let $n \ge 1$ processes form a ring and communicate only by asynchronous message passing over reliable FIFO channels between ring neighbours; all processes start simultaneously (each initiates the algorithm), there is no central controller, the ring size $n$ is not supplied to the processes, and each process starts knowing only its own label, the labels being distinct elements of an infinite totally ordered set $L$. A *maximum-finding algorithm* is a distributed algorithm that, on every ring and every assignment of distinct labels, terminates with the maximum label determined. Let $H_n = \sum_{k=1}^{n} 1/k$.

1. (Unidirectional rings, average case; Theorem 3.2.) Suppose every process sends only to its clockwise neighbour. For every maximum-finding algorithm and every set $X \subseteq L$ of $n$ labels, the following average is at least $n H_n$: for each of the $(n - 1)!$ cyclic arrangements of the labels of $X$ on the ring, take the maximum number of messages sent over all choices of message delays, and average these maxima uniformly over the arrangements.
2. (Bidirectional rings.) If processes may send to both neighbours, every maximum-finding algorithm sends $\Omega(n \log n)$ messages in the worst case.

Since $H_n = \ln n + O(1)$, the bound in part 1 is $(\ln 2)\, n \log_2 n + O(n)$. The Chang–Roberts algorithm, whose average message count $n H_n$ is already on the main graph, shows that part 1 is tight; the lower bound holds for every algorithm and is the new result here.

## Expansion

The proof rests on an *exhaustive traces* lemma: in a unidirectional ring, consider the execution with all messages delayed so that processes act in a fixed synchronous-like order; the information a message can carry after travelling $k$ links is a function of the sequence of $k$ consecutive labels preceding its position, and for a maximum-finding algorithm, for every label $x$ and every $k$ smaller than the distance from $x$ to the next larger label in the clockwise direction, some message must traverse the link following the $k$-th successor of $x$ carrying a trace that depends on the $k$ labels starting at $x$: otherwise two arrangements that agree on that segment but differ in where the maximum lies would be indistinguishable to a process that must decide. Distinct pairs $(x, k)$ give distinct traces on the same link, so the number of messages in the worst-delay execution of an arrangement is at least the sum over labels of the clockwise distance to the next larger label. Averaging over the $(n - 1)!$ cyclic arrangements, the label of rank $k$ (with $k - 1$ larger labels) has expected distance $n/k$ to the next larger label, which sums to $n H_n$. For bidirectional rings the same argument is applied to traces growing in both directions, losing only a constant factor.

Key unstated prerequisites needed before this node is ready for formalization:

- Asynchronous unidirectional rings with FIFO channels, simultaneous start and no knowledge of $n$.
- Worst-case message delays for a fixed arrangement and the uniform average over cyclic arrangements.
- The exhaustive traces lemma relating messages on a link to label segments.
- The expected distance $n/k$ from the label of rank $k$ to the next larger label in a random cyclic arrangement.

## Depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)

## Proof depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Message complexity of Chang–Roberts and Peterson ring election](../../distributed-execution-models/rings-trees-quorums-and-clocks/message-complexity-of-chang-roberts-and-peterson-ring-election.md)

## Sources

- Jan K. Pachl, Ephraim Korach and Doron Rotem, "Lower bounds for distributed maximum-finding algorithms", Journal of the ACM 31(4) (1984), 905–918, [https://doi.org/10.1145/1634.1889](https://doi.org/10.1145/1634.1889) (main results).
