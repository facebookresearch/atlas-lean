# Idealized slotted multiaccess model

The idealized slotted multiaccess model has many nodes sharing one channel in fixed time slots: a slot carries a packet exactly when one node transmits in it, and every node learns at once whether the slot was idle, a success or a collision.

**Assumptions.** There are $m$ transmitting nodes and one receiver (equivalently, $m$ nodes that all hear each other).

1. *Slotted system.* All packets have the same length and need one time unit, a *slot*; transmitters are synchronized so that each reception starts at an integer time and ends before the next.
2. *Poisson arrivals.* Packets arrive at the $m$ nodes according to independent Poisson processes, each of rate $\lambda/m$, so $\lambda$ is the overall arrival rate, in packets per slot.
3. *Collision or perfect reception.* If two or more nodes send in a slot there is a collision and the receiver learns nothing about the packets; if exactly one node sends, its packet is received correctly.
4. *0, 1, e immediate feedback.* At the end of each slot every node learns whether 0 packets, 1 packet, or more than one packet (e, for error) were sent in it.
5. *Retransmission of collisions.* Every packet involved in a collision must be retransmitted in some later slot, until it is received; a node holding such a packet is *backlogged*.
6. Either (6a) *no buffering*: while a node has a packet waiting or colliding, new arrivals at that node are discarded; or (6b) *infinite set of nodes* ($m = \infty$): every new packet arrives at a new node.

**Slotted Aloha.** In this model, slotted Aloha has each unbacklogged node transmit a newly arrived packet in the first slot after its arrival, and each backlogged node retransmit in each later slot independently with a fixed probability $q_r \in (0, 1]$, so that the waiting time after a collision is geometric, until success.

*Boundaries.* The assumptions are idealizations: there is no noise or capture (a receiver decoding one of several overlapping packets), no carrier sensing and no early collision detection, feedback is immediate, and Poisson arrivals are unrealistic for multipacket messages. Assumption (6b) gives an upper bound on the delay achievable with finitely many buffered nodes, since each node may treat each of its packets as a separate virtual node; (6a) is the less abstract alternative. The model is about contention and throughput, not about interference geometry or radio propagation.

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

None.

## Sources

- D. Bertsekas and R. Gallager, *Data Networks*, 2nd edition, Prentice Hall, 1992, Chapter 4 ("Multiaccess Communication"); chapter text published by the first author at [source text](https://web.mit.edu/dimitrib/www/datanets.html), Section 4.2.1 ("Idealized Slotted Multiaccess Model", pp. 275–277): assumptions 1–5, 6a, 6b and their discussion; Section 4.2.2 (pp. 277–278): the slotted Aloha rule and geometric retransmission with probability $q_r$.
