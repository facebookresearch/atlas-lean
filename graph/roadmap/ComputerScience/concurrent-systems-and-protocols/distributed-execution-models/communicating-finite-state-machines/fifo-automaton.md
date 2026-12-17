# FIFO automaton with empty-queue acceptance

A FIFO automaton has a finite set $Q$ of control states, designated initial and final states in $Q$, a finite message alphabet $M$, and a relation of labeled transitions between states in $Q$. For each $m\in M$, there are two distinct action labels: the enqueue label $!m$ appends $m$ to the tail of a single unbounded queue, and the dequeue label $?m$ removes the head symbol only if it is $m$. The silent label $\varepsilon$ is distinct from every enqueue and dequeue label and leaves the queue unchanged. An accepting run is a finite sequence of enabled transitions from the initial state with an empty queue to the final state with an empty queue. The emptiness problem asks whether there is no accepting run.

## Depends on

None.

## Proof depends on

None.

## Sources

- Cinzia Di Giusto, Davide Ferré, Étienne Lozes and Nicolas Nisse, "Weakly Synchronous Systems with Three Machines Are Turing Powerful", Reachability Problems (RP 2023), LNCS 14235, 2023, doi:10.1007/978-3-031-45286-4_3; arXiv:2308.10578v1, Section 2, paragraph preceding Lemma 2.1, p. 5.
