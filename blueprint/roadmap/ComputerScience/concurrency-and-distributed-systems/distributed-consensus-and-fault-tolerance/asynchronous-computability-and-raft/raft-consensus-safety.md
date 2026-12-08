# Raft leader election and log-matching safety

Raft guarantees election safety (at most one leader per term), log matching, leader completeness and state-machine safety across asynchronous networks with crash failures.

## Expansion

Break into Raft server state and RPC transitions, quorum-intersection proof of election safety, inductive proof of log matching, leader completeness via up-to-date log checks, and state-machine safety.

## Sources

- Diego Ongaro and John Ousterhout, In search of an understandable consensus algorithm, *Proceedings of USENIX ATC 2014*, pp. 305–319.
