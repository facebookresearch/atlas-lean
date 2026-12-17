# Deterministic three-counter machines with an unread step counter

A machine has a finite nonempty set of states $Q$, an initial state $s_1\in Q$, and three counters taking values in $\mathbb N=\{0,1,2,\ldots\}$. A configuration is a state and the three counter values. The instructions form a partial function of the current state and the two zero tests for the first and second counters. An instruction specifies a new state and adds one of $-1,0,1$ to each of the first two counters, with subtraction permitted only from a positive value. Every instruction adds $1$ to the third counter, whose value is never tested. The run starts in $(s_1,0,0,0)$ and halts when there is no applicable instruction.

## Depends on

None.

## Proof depends on

None.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "All-Instances Termination of Chase is Undecidable", ICALP 2014, Part II, doi:10.1007/978-3-662-43951-7_25; arXiv:1401.4840v2, Section 3.2, definition of the machine model, p. 7.
