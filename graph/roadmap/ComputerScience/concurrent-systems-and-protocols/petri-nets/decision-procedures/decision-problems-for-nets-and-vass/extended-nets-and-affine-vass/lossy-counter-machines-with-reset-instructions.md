# Lossy counter machines with reset instructions

In the reset presentation, a lossy counter machine has a finite set $Q$ of states with initial state $q_0 \in Q$, a finite set $C$ of counters and a finite set of instructions. A configuration $(q,v)$ gives the current state $q \in Q$ and the values $v : C \to \mathbb N$, where $0 \in \mathbb N$.

An instruction specifies a source state, a target state and one operation on a counter $c \in C$. From the source state it moves to the target state and changes only $v(c)$:

- an increment adds one;
- a decrement requires a positive value and subtracts one;
- a reset assigns zero without a test.

A step may instead be a spontaneous loss: subtract one from any positive counter without changing the state or any other counter. A run is a sequence of configurations in which each successive pair is related by one step.

## Depends on

None.

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, Pritha Mahata and Richard Mayr, "Dense-Timed Petri Nets: Checking Zenoness, Token Liveness and Boundedness", *Logical Methods in Computer Science* 3(1:1), 2007, <https://doi.org/10.2168/LMCS-3(1:1)2007>; read in [arXiv:cs/0611048v2](https://arxiv.org/abs/cs/0611048v2), Section 6.1, p. 48.
