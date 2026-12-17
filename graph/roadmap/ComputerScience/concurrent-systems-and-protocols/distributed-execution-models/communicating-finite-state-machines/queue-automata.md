# Queue automata

A queue automaton has a finite set of control states, a finite message alphabet $M$, and a finite set of rules. Its configurations are pairs $(p,w)$, where $p$ is a control state and $w\in M^*$ is the content of its single unbounded, reliable FIFO queue, written from head to tail. Each rule specifies source and destination states and either appends a specified letter $a\in M$ or removes a specified letter $a\in M$ from the head. An append changes $w$ to $wa$; a removal is enabled only on a word $aw'$ and changes it to $w'$. The same automaton performs both operations, and the queue never loses messages on its own.

## Depends on

- [Message channel semantics](../message-channel-semantics.md)

## Proof depends on

None.

## Sources

- Petr Jančar, Prateek Karandikar and Philippe Schnoebelen, "On Reachability for Unidirectional Channel Systems Extended with Regular Tests", Logical Methods in Computer Science 11(2:2), 2015, doi:10.2168/LMCS-11(2:2)2015, arXiv:1406.5067v5; Section 1, p. 1, and Section 3.2, p. 6.
