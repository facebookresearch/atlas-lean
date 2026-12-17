# Sender parity tests simulate a queue automaton

Given a queue automaton over $M$, construct a unidirectional channel system over $M$ as follows. Sender retains the queue automaton's control states and implements each append rule by writing the specified letter to $\mathtt r$. For each rule removing $a\in M$, replace the rule by two paths with fresh private intermediate states. The path indexed by $b\in\{0,1\}$ first tests that the length of $\mathtt r$ is congruent to $b$ modulo $2$, then sends $a$ on $\mathtt l$, and finally tests that the length of $\mathtt r$ is congruent to $1-b$ modulo $2$ before entering the rule's destination. Receiver has an idle state $q_*$ and, for each $a\in M$, a distinct intermediate state. Its only rules read $a$ from $\mathtt l$ to enter that state from $q_*$, then read $a$ from $\mathtt r$ to return to $q_*$. For any original control states $p,p'$ and words $u,v\in M^*$, the queue automaton has a finite run from $(p,u)$ to $(p',v)$ if and only if the constructed system has a finite run from $(p,q_*,u,\varepsilon)$ to $(p',q_*,v,\varepsilon)$, where $\varepsilon$ is the empty word. At each completed read path, the requested letter has been removed from the head of $\mathtt r$; losing the request or requesting a letter that is not at the head prevents that path from completing.

## Depends on

- [FIFO automata and their traces](fifo-automata.md) — use runs from arbitrary configurations, not just traces from the initial configuration. With no control states the simulation claim is vacuous.
- [Unidirectional channel systems with regular tests](unidirectional-channel-system-semantics.md)

## Proof depends on

None.

## Sources

- Petr Jančar, Prateek Karandikar and Philippe Schnoebelen, "On Reachability for Unidirectional Channel Systems Extended with Regular Tests", Logical Methods in Computer Science 11(2:2), 2015, doi:10.2168/LMCS-11(2:2)2015, arXiv:1406.5067v5; Section 3.1, p. 5, and Section 3.2, p. 6, Figure 2 and protocol steps (1)–(6).
