# Itai–Rodeh randomized leader election on anonymous rings

On an anonymous ring of n ≥ 2 identical processors that know n, randomized algorithms elect a unique leader with probability 1, with on average at most 2.442n bits synchronously and O(n log n) bits asynchronously; without knowledge of n, the ring size can be computed only with error probability, and certain correctness rules out explicit termination.

**Theorem (Itai and Rodeh, 1990).** Consider a ring of $n \ge 2$ indistinguishable processors: all run the same program from the same initial state, have no identifiers, and communicate only by sending messages to their clockwise neighbour (a unidirectional, oriented ring); channels are reliable and FIFO. In the synchronous model all processors wake up in the same round; in the asynchronous model all processors start spontaneously and message delays are arbitrary but finite. A *leader election algorithm* must bring the ring to a state in which exactly one processor is designated the leader. Randomized algorithms may let each processor draw independent random bits. (For $n = 1$ a processor can elect itself immediately, and no symmetry argument applies; deterministic election is impossible for every $n \ge 2$, a result already on the main graph.)

1. Suppose every processor knows $n$. Then there are randomized leader election algorithms that elect a unique leader with probability $1$; they may run forever on a probability-zero set of executions, and they terminate within finite expected time. In the synchronous model the simplest of them transmits on average at most $2.442\,n$ bits and runs in $O(n)$ expected rounds, and in the asynchronous model there is one that transmits $O(n \log n)$ bits on average.
2. Suppose $n$ is not known. Then no algorithm that lets the processors explicitly terminate computes the ring size correctly with probability $1$ on all rings: for every such algorithm there are ring sizes on which it outputs a wrong size with positive probability. An algorithm that is required to be correct with certainty can at most bring the ring to a quiescent state, in which no processor initiates communication, without any processor detecting that this has happened.

## Expansion

The randomized algorithms of part 1 run in phases; in each phase the remaining candidates draw random values and circulate them around the ring, a candidate survives only if no candidate drew a larger value, and the known ring size lets a message detect when it has returned to its origin and whether its value was unique. Each phase eliminates a constant fraction of the candidates in expectation and leaves at least one, which gives termination with probability $1$ and the stated expected bit counts. Part 2 uses replication: if an algorithm terminated with the answer $n$ in some execution on a ring of size $n$, then on a ring of size $kn$ the execution in which every segment of $n$ processors draws the same random bits and the scheduler delivers the corresponding messages in the same order (possible on the larger ring with FIFO channels, since every processor sees exactly the messages it saw in the small ring) has positive probability and ends with every processor terminating with the wrong answer $n$. Quiescence without detection escapes this argument because no processor ever commits to an answer.

Key unstated prerequisites needed before this node is ready for formalization:

- Unidirectional anonymous rings with FIFO channels, simultaneous or spontaneous start, and independent random bits.
- The phase-based randomized elimination algorithm and its expected bit complexity.
- Replication of executions on rings of size $kn$ with matching random bits and message orders.
- Explicit termination versus quiescence.

## Depends on

None.

## Proof depends on

- [Symmetry is preserved on an anonymous ring](../ring-state-const.md)

## Sources

- Alon Itai and Michael Rodeh, "Symmetry breaking in distributed networks", Information and Computation 88(1) (1990), 60–87, [https://doi.org/10.1016/0890-5401(90)90004-2](https://doi.org/10.1016/0890-5401%2890%2990004-2) (main results, stated in the abstract).
