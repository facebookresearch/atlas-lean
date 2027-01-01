# Unidirectional channel systems with regular tests

A unidirectional channel system with tests has a finite message alphabet $M$, two agents called Sender and Receiver with disjoint finite sets of control states and finite rule sets, and two unbounded FIFO channels $\mathtt r$ and $\mathtt l$. A configuration $(p,q,u,v)$ records the Sender and Receiver states $p,q$ and the contents $u,v\in M^*$ of $\mathtt r,\mathtt l$, respectively, with each word written from head to tail. Each rule gives a source and destination state of its agent, a channel, and an action. Sender can append a letter to the chosen channel; Receiver can remove a specified letter only when it is at the head of the chosen channel. Either agent can take a test rule exactly when the chosen channel's word lies in the rule's specified regular language over $M$, or take a rule with no channel action. A rule changes only its agent's state and, in a send or read, the chosen channel. In a separate loss step, one occurrence at any position in $\mathtt l$ may be deleted without changing the states or $\mathtt r$. There are no losses on $\mathtt r$. A finite run is a sequence of successive rule or loss steps, possibly of length zero.

## Depends on

- [Message channel semantics](../message-channel-semantics.md)
- [Lossy channel systems](lossy-channel-systems.md)

## Proof depends on

None.

## Sources

- Petr Jančar, Prateek Karandikar and Philippe Schnoebelen, "On Reachability for Unidirectional Channel Systems Extended with Regular Tests", Logical Methods in Computer Science 11(2:2), 2015, doi:10.2168/LMCS-11(2:2)2015, arXiv:1406.5067v5; Sections 2.1–2.2, pp. 3–4, and Section 2.3, p. 4.
