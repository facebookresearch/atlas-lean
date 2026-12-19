# Lamport's acceptor and fast-learning lower bounds for asynchronous consensus

For asynchronous consensus with proposers, acceptors and learners and non-Byzantine failures, if every set of n − f acceptors is a quorum then n > 2f except in one three-agent case, and if moreover every n − e acceptors allow two-message-delay learning for two proposers then n > 2e + f unless the learners are exactly those two proposers.

**Theorem (Lamport, 2006).** Consider a consensus algorithm described by three fixed sets of agents (proposers, acceptors and learners, not necessarily disjoint), with finitely many acceptors, $n$ of them, at least two proposers, at least two learners and at least two proposable values. An *asynchronous algorithm* is a nonempty set of scenarios (sets of events closed under causal precedence) that is closed under prefixes and under the union of two continuations of a common prefix performed by disjoint sets of agents; a *consensus algorithm* is one that is nontrivial (only a proposed value is learned) and consistent (any two learned values are equal). A set $Q$ of acceptors is *accepting* for a proposer $p$ if for every value $v$ and learner $l$ some scenario with agents in $\{p, l\} \cup Q$ has $p$ propose $v$ and $l$ learn $v$; a *quorum* is an accepting set for every proposer that can bring every learner to learn after any scenario; a set $M$ is *fast-accepting* for $p$ if for every $v$ and $l$ some scenario of depth at most $2$ with agents in $\{p, l\} \cup M$ has as its only source an event in which $p$ proposes $v$ and contains an event in which $l$ learns $v$. Then:

1. (acceptor lower bound) if $f \le n$ and every set of $n - f$ acceptors is an accepting set for every proposer of a consistent asynchronous algorithm, then either $n > 2f$, or $f = 1$ and there are three agents $a_1, a_2, a_3$ such that $\{a_1, a_2\}$ is the set of acceptors, $\{a_1, a_3\}$ the set of proposers and $\{a_2, a_3\}$ the set of learners;
2. (fast learning) if $e$ and $f$ are natural numbers with $f > 0$ and $e \le f \le n$, every set of $n - f$ acceptors is a quorum for an asynchronous consensus algorithm, and every set of $n - e$ acceptors is fast-accepting for two distinct proposers $p_1$ and $p_2$, then $n > 2e + f$ or the set of learners equals $\{p_1, p_2\}$.

In the source's notation, a set $Q$ is a quorum if it is accepting for every proposer and satisfies the extension condition: for every scenario $\mathcal S$ of the algorithm and every learner $l$, there is an extension of $\mathcal S$ by events of agents in $Q \cup \{l\}$ only in which $l$ learns some value. Roles may overlap, and the exceptions in both items are material: they are exactly the configurations in which an agent's double role lets it combine information that the general argument assumes separated (in item 2, the learners being precisely the two fast proposers). Failures are non-Byzantine: agents may stop, and messages may be lost or duplicated but not undetectably corrupted. The bound of item 2 is attained by Fast Paxos.

## Expansion

Both bounds come from the Scenario Union Lemma: scenarios of an asynchronous algorithm performed by disjoint sets of agents can be combined into one scenario. For item 1, the Accepting Lemma states that if $Q_i$ is accepting for $p_i$ then $\{p_1, l_1\} \cup Q_1$ and $\{p_2, l_2\} \cup Q_2$ intersect, since otherwise the union of a scenario in which $l_1$ learns $v_1$ with one in which $l_2$ learns $v_2 \neq v_1$ violates consistency; if $n \le 2f$ there are two disjoint sets of $n - f$ acceptors, and a case analysis on how proposers and learners overlap the acceptors, which is delicate only when $n < 4$, produces the contradiction except in the three-agent case. For item 2, the Fast Accepting Lemma shows, under conditions on proposers and learners, that two fast-accepting sets and a quorum must have a common acceptor: otherwise one builds an initial scenario extendable either to a fast scenario learning $v_1$ or to one learning $v_2$ by agents outside the quorum, while the quorum must let a further learner learn some value. When $n \le 2e + f$ there are two sets of $n - e$ acceptors and one of $n - f$ with empty common intersection.

The source's appendix states the definitions and theorems formally in TLA+ and gives structured proofs, which can guide a formalization.

Key unstated prerequisites needed before this node is ready for formalization:

- Scenarios as finite sets of events with an acyclic causal precedence relation, prefixes, and depth (number of message delays).
- The axioms A1 (prefix closure) and A2 (union of independent continuations) defining asynchronous algorithms, and the Scenario Union Lemma.
- Accepting sets, quorums and fast-accepting sets as defined in the source.
- The Accepting Lemma and the Fast Accepting Lemma.
- Finite-set arithmetic: sets of sizes $n - e$, $n - e$ and $n - f$ in an $n$-set always share an element iff $n > 2e + f$.

## Depends on

- [Quorum system](../../paxos-consensus/quorum-system.md)

## Proof depends on

- [Quorum system](../../paxos-consensus/quorum-system.md)

## Sources

- Leslie Lamport, "Lower bounds for asynchronous consensus", *Distributed Computing* 19(2), 2006, 104–125, [https://doi.org/10.1007/s00446-006-0155-x](https://doi.org/10.1007/s00446-006-0155-x) (Acceptor Lower Bound Theorem and Fast Learning Theorem).
- Leslie Lamport, "Lower Bounds for Asynchronous Consensus", Microsoft Research Technical Report MSR-TR-2004-72, revised 20 August 2005, minor corrections 19 January 2006, [https://lamport.azurewebsites.net/pubs/lower-bound.pdf](https://lamport.azurewebsites.net/pubs/lower-bound.pdf) (Section 2.1 for the definitions and the Agent and Value Assumptions; Section 2.2, Accepting Lemma and Acceptor Lower Bound Theorem; Section 2.3, Fast Accepting Lemma and Fast Learning Theorem; Section 1 for the failure model; read in this version).
