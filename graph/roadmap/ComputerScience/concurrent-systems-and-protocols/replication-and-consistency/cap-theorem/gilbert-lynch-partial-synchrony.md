# Gilbert and Lynch's partially synchronous network

Nodes exchange messages and do not crash. Each node can measure elapsed time on its own clock and schedule an action for a specified delay after an event. The clocks run at a common rate but need not agree on the time.

Two bounds are known to the nodes:

- $t_{\mathrm{msg}}$ bounds the time from sending a message to its delivery, if it arrives at all.
- $t_{\mathrm{local}}$ bounds the time from receipt of a message until the receiving node processes it. The local computation itself is instantaneous.

There is no restriction on the pattern or number of losses. A partition may last forever. Any message sent between different components during the partition is lost, not held for later delivery. An execution is *loss-free* if every message sent between nodes is delivered.

The executions considered are *admissible*: real time grows without bound in each of them. The following assumptions make explicit the conditions on implementations used in the partition argument:

- From every state, the implementation accepts client requests and permitted message deliveries when they occur. It admits a strategy for its local choices under which only finitely many internal actions and outputs occur in each bounded time interval (*receptiveness*).
- The I/O feasibility assumption here is that every finite execution prefix has an admissible extension realising any schedule of further client requests and any choice of losses and delivery times for sent messages consistent with the prefix and the bounds above. Input schedules have only finitely many events in each bounded time interval. In particular, clients may remain silent for arbitrarily long intervals while the partition persists.
- Each component's possible behaviour depends only on its local state, local events and elapsed time. For a partition in force from the start, local executions of the isolated components over the same time interval may be combined without changing either component's local events or their times.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Gilbert and N. Lynch, "Brewer's conjecture and the feasibility of consistent, available, partition-tolerant web services", *ACM SIGACT News* 33(2):51–59, 2002, [author's copy](https://www.comp.nus.edu.sg/~gilbert/pubs/BrewersConjecture-SigAct.pdf), end of §1, §§2.3 and 4.1, §4.2 (proof of Theorem 2) and §4.3.
- D. K. Kaynar, N. Lynch, R. Segala and F. Vaandrager, [*The Theory of Timed I/O Automata*](https://groups.csail.mit.edu/tds/papers/Lynch/Monograph-second-edition.pdf), 2nd ed., Morgan & Claypool, 2010, §3.4.1, p. 18 (admissibility and limit time), §4.2, pp. 31–33 (timed executions), §5.1.1, pp. 57–58 (composition and Theorem 5.4), §7.1, p. 85 (input enabling), and §§7.3.1–7.3.3, pp. 86–89 (I/O feasibility, progress and receptiveness).
