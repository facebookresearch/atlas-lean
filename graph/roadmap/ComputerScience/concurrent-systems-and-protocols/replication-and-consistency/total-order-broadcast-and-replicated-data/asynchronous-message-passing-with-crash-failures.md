# Asynchronous message passing with crash failures

Let $P$ be the finite set of processes of an asynchronous message-passing system. Each process follows its protocol until it crashes, if ever, and takes no further steps after a crash. For a given execution, let $F \subseteq P$ be the set of processes that crash at some point in it. The processes in $F$ are *faulty* for that execution, even when referring to events before their crashes. The *correct* (non-faulty) processes are those in $P \setminus F$.

Each point-to-point channel holds a multiset of messages in transit. Delivery removes the delivered copies in no prescribed order. With crashes, an execution is *fair* if every correct process takes infinitely many computation steps and every message in transit to a correct process is eventually received. That is, the receipt occurs after finitely many further events, with no fixed bound on the delay.

## Depends on

- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)

## Sources

- J. Aspnes, *Notes on Theory of Distributed Systems*, Yale University, arXiv:2001.04235v6 (18 May 2026), Sections 1.1 (p. 3), 2.1–2.2 (pp. 8–10), 9.3 (p. 72, terminology for faulty processes), 11.3–11.4 (pp. 88–89, fairness) and Chapter 13 (pp. 102–104).
