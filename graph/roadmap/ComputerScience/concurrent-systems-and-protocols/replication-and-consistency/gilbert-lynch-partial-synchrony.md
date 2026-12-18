# Gilbert and Lynch's partially synchronous network

Nodes exchange messages and do not crash. Each node can measure elapsed time on its own clock and schedule an action for a specified delay after an event. The clocks run at a common rate but need not agree on the time.

Two bounds are known to the nodes:

- $t_{\mathrm{msg}}$ bounds the time from sending a message to its delivery, if it arrives at all.
- $t_{\mathrm{local}}$ bounds the time from receipt of a message until the receiving node processes it. The local computation itself is instantaneous.

There is no restriction on the pattern or number of losses. During a partition, no message crosses from one component to another. The executions considered are admissible: real time grows without bound in each of them. An execution is *loss-free* if every message sent between nodes is delivered.

## Sources

- S. Gilbert and N. Lynch, "Brewer's conjecture and the feasibility of consistent, available, partition-tolerant web services", *ACM SIGACT News* 33(2):51–59, 2002, [author's copy](https://www.comp.nus.edu.sg/~gilbert/pubs/BrewersConjecture-SigAct.pdf), end of §1, §§2.3 and 4.1, §4.2 (proof of Theorem 2) and §4.3.
- D. K. Kaynar, N. Lynch, R. Segala and F. Vaandrager, [*The Theory of Timed I/O Automata*](https://groups.csail.mit.edu/tds/papers/Lynch/Monograph-second-edition.pdf), 2nd ed., Morgan & Claypool, 2010, §3.4.1, p. 18 (admissibility and limit time), and §4.2, pp. 31–33 (timed executions).
