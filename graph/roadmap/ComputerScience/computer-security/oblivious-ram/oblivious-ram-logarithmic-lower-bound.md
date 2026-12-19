# Oblivious RAM lower bound without balls-and-bins restrictions

Larsen and Nielsen proved that online oblivious RAMs need logarithmic amortized bandwidth overhead even when the server memory may hold arbitrarily encoded data, removing the balls-and-bins restriction of earlier lower bounds.

**Theorem (Larsen–Nielsen, 2018).** Fix integers $n \ge 1$ (number of logical blocks), $r \ge 1$ (bits per logical block), $w \ge 1$ (bits per server cell) and $m \ge 1$ (bits of client memory) with $m < n r$. An online oblivious RAM is a randomized client that stores an array of $n$ blocks of $r$ bits on a server of $w$-bit cells, keeps at most $m$ bits between operations, receives a sequence of read and write operations one at a time, must answer every read with the value of the most recent write to that address before it receives the next operation, and whose security is defined on the per-operation partitioned access trace: for any two operation sequences of the same length, the sequences of server cell addresses probed while processing operation $1$, operation $2$, and so on, are computationally indistinguishable to a probabilistic polynomial-time server. In the oblivious cell-probe model, where the client's computation is free and only server cell probes are counted, every such oblivious RAM has the following property: there is a sequence of $L = \Theta(n)$ operations on which the expected total number of probed server cells is $\Omega\big(L \cdot (r/w) \log(n r/m)\big)$. In particular, when $r = w$ and $m \le n^{1 - \epsilon} r$ for a constant $\epsilon > 0$, the expected amortized overhead on such sequences is $\Omega(\log n)$ probes per operation.

## Expansion

The proof adapts the information-transfer method of Pătraşcu and Demaine for dynamic data structures. Build a balanced binary tree over the $L$ time steps of a carefully chosen operation sequence and, for each node, count the cells written during its left subtree and later probed during its right subtree. For a sequence that writes random blocks in the left subtree and reads the same addresses in the right subtree, the reads must recover about $r$ bits per operation that the client memory cannot hold, so the number of such probes is large; the partitioned-trace security requirement then forces the same probe counts, up to negligible loss in distinguishing advantage, on every sequence of the same length, including sequences chosen so that every tree node witnesses such a transfer. Summing over the $\log(L)$ levels gives the bound. The client-memory term $m$ enters because up to $m$ bits can be carried across a node boundary without being stored on the server. The Goldreich–Ostrovsky bound is historical background only: it applies to balls-and-bins schemes and is not used in this argument.

Key unstated prerequisites needed before this node is ready for formalization:

- The online oblivious RAM model with logical block size $r$, server cell size $w$, client memory $m$, and per-operation partitioned access traces.
- The oblivious cell-probe model, in which only server probes are charged.
- The information-transfer tree argument for lower bounds on dynamic data structures, with the treatment of client memory.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Proof depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Sources

- K. G. Larsen and J. B. Nielsen, "Yes, There is an Oblivious RAM Lower Bound!", Advances in Cryptology – CRYPTO 2018, LNCS 10992, 523–542, [https://doi.org/10.1007/978-3-319-96881-0_18](https://doi.org/10.1007/978-3-319-96881-0_18) (Theorem 1 and Discussion 1; the $\Omega(\log n)$ regime as stated after Theorem 1).
