# Message channel semantics

In the [asynchronous message-passing model](asynchronous-message-passing-systems.md), consider a channel from process $p$ to process $q$. Its specification constrains the sequence of send and deliver events. We assume crash-stop failures: a *correct* process never crashes and takes infinitely many steps. Each message $m$ has a unique identifier that includes the sender's identity. Retransmissions of $m$ carry the same identifier.

- **Perfect (reliable) link.** It satisfies three properties:
    - *reliable delivery*: if a correct $p$ sends $m$ to a correct $q$, then $q$ eventually delivers $m$;
    - *no duplication*: no message is delivered more than once;
    - *no creation*: every delivery of $m$ from $p$ at $q$ is preceded by a send of $m$ from $p$ to $q$.

    The channel state is a multiset of messages in transit, and delivery order is arbitrary.
- **FIFO link.** A reliable link that also delivers the messages from $p$ to $q$ in the order they were sent. Its state is a queue.
- **Fair-loss link.** It satisfies three properties:
    - *fair loss*: if a correct $p$ sends $m$ to a correct $q$ infinitely often, then $q$ delivers $m$ infinitely often;
    - *finite duplication*: a message sent finitely often is delivered only finitely often;
    - *no creation*, as above.
- **Stubborn link.** It satisfies two properties:
    - *stubborn delivery*: if a correct $p$ sends $m$ at least once to a correct $q$, then $q$ delivers $m$ infinitely often;
    - *no creation*, as above.
- **Duplicating link.** It may re-deliver any message from the history of sent messages, which never shrinks.

## Remarks

The source's claims beyond the statement above.

Guerraoui (2024, slides 40 and 42) gives two implementations. The first implements a stubborn link by retransmitting each message forever over a fair-loss link and passing on each delivery. The second implements a perfect link over a stubborn link by delivering only the first copy of each message.

## Depends on

- [Asynchronous message-passing systems](asynchronous-message-passing-systems.md)

## Sources

- R. Guerraoui, *Distributed Algorithms*, EPFL CS-451, introductory lecture (2024), slides 36–43: crash-stop failures, message identifiers, fair-loss, stubborn and perfect links and their implementations. We use FL2 on slide 38, which does not require a correct sender, unlike FLL2 in Maxime Kjaer's notes (18 September 2018).
- EPFL Distributed Programming Laboratory, *Distributed Algorithms: Communication Channels in Practice*, CS-451 (2017), slides 2–11, especially slide 11 for reliable FIFO links.
- J. Aspnes, *Notes on Theory of Distributed Systems*, Yale University, arXiv:2001.04235v6 (18 May 2026), §§2.1–2.2 and 2.4 (channels as multisets, delivery order and FIFO), Chapter 13, p. 102 (steps of non-faulty processes).
- A. Finkel and E. Lozes, “Synchronizability of communicating finite state machines is not decidable”, *Logical Methods in Computer Science* 19(4), 2023, §§2.2–2.3, p. 33:4 (FIFO queues).
- J. Gray and L. Lamport, “Consensus on Transaction Commit”, *ACM Transactions on Database Systems* 31(1), 2006, Appendix A.2, p. 152, variable `msgs` (persistent message history and repeated delivery).
- *CS-451 Distributed Algorithms*, course notes on the EPFL course of that name, <https://www.kjaer.io/distributed-algorithms/>: fair-loss links (properties FLL1–FLL3), stubborn links (SL1–SL2) with their implementation by retransmitting forever over a fair-loss link, perfect links (PL1–PL3), and FIFO order. The notes follow C. Cachin, R. Guerraoui and L. Rodrigues, *Introduction to Reliable and Secure Distributed Programming*, 2nd ed., Springer, 2011.
