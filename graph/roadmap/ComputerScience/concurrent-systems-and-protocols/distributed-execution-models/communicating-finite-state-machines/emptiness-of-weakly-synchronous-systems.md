# Emptiness of weakly synchronous systems with three machines is undecidable

Weakly synchronous executions of communicating machines proceed in phases in which every machine first sends and then receives. For point-to-point FIFO communication, deciding whether such a system with three machines has any accepting execution is undecidable, and the same holds under causally ordered communication.

**Setting (Di Giusto, Ferré, Lozes and Nisse).** Fix finite sets of processes and messages. A point-to-point message sequence chart (MSC) is a finite set of send events $!p\,q\,m$ and receive events $?p\,q\,m$ ($p \ne q$), totally ordered on each process, with a matching relation from sends to receives such that every receive has a unique matching send, the union of process order and matching is acyclic, and messages from $p$ to $q$ are received in the order sent (FIFO). An MSC is *weakly synchronous* if it is a concatenation $M_1 \cdots M_n$ in which, within each $M_i$, the set of send events is downward closed for the causal order of $M_i$. A *communicating system* has, for each process $p$, a finite transition system over the actions of $p$ with an initial and a final state; an *accepting run* on an MSC labels each event by a transition of its process so that each process goes from its initial to its final state and every message sent is received. The system is *weakly synchronous* if every MSC of its language is weakly synchronous, and the *emptiness problem* asks whether its language is empty.

**Theorem (Di Giusto, Ferré, Lozes and Nisse).** The emptiness problem for weakly synchronous point-to-point communicating systems with three processes is undecidable.

The input is a system of three finite transition systems over finite sets of processes and messages, and it is promised to be weakly synchronous. An MSC may be empty, so a system in which every process's initial state is its final state has a nonempty language; a machine may also move between states without an action, as the source's runs allow. Since an MSC is weakly synchronous and causally ordered exactly when it is weakly synchronous and point-to-point, the emptiness problem for weakly synchronous causally ordered systems with three processes is undecidable as well. Three is the threshold: with two machines every point-to-point MSC is also a mailbox MSC and reachability is decidable, as it is for weakly synchronous systems with mailbox communication; undecidability for four or more machines had been shown earlier.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [FIFO automaton with empty-queue acceptance](fifo-automaton.md)
- [Transition normal form for FIFO automata](fifo-automaton-transition-normal-form.md)
- [Paired sending and receiving force equal channel words](three-process-channel-word-equality.md)

## Expansion

The starting problem is emptiness for a [FIFO automaton](fifo-automaton.md). Its undecidability is cited as Lemma 2.1 of Di Giusto, Ferré, Lozes and Nisse, which refers to Finkel and Lozes (ICALP 2017, Lemma 4) for the proof. That undecidability result remains a separate prerequisite.

The reduction uses the [transition normal form](fifo-automaton-transition-normal-form.md) and encodes the automaton in three processes. Process $a$ represents an enqueue by sending to $b$ and a dequeue by sending to $c$. Processes $b$ and $c$ send paired copies of their message words, and all three processes receive matching words from their two peers. The [channel-word equality lemma](three-process-channel-word-equality.md) accounts for equality of the complete words that $a$ sends to $b$ and $c$, including dummy symbols. The precise transition construction, its one-phase weak-synchrony guarantee, and both directions of the accepting-run equivalence in Theorem 4.1 remain separate steps. Equality of the complete words does not rule out a simulated dequeue preceding its enqueue. The forward direction inserts dummy actions and completes a FIFO automaton run to a three-process run (Lemmas C.1–C.5). The reverse direction uses the prefix-order argument and deletes dummy actions to recover a legal FIFO automaton run (Lemmas C.7–C.8, together with C.6).

The motivating graph argument remains separate: Lemma 3.1 realizes the graph template as a minor of a three-process, one-phase chart; Lemma 3.2 identifies a grid in the template and gives a treewidth lower bound; and Theorem 3.3 deduces that these charts have unbounded treewidth. This argument guides the reduction but does not establish the accepting-run equivalence.

## Sources

- Cinzia Di Giusto, Davide Ferré, Étienne Lozes and Nicolas Nisse, "Weakly Synchronous Systems with Three Machines Are Turing Powerful", Reachability Problems (RP 2023), Lecture Notes in Computer Science 14235, pp. 28–41, Springer, 2023, <https://doi.org/10.1007/978-3-031-45286-4_3>; the definitions of Section 2 (MSCs, weakly synchronous MSCs, communicating systems and emptiness), Lemma 2.1 (emptiness of FIFO automata), Theorems 3.3 and 3.4 (unbounded treewidth), Theorem 4.1, Theorem 4.2 (the main theorem) and Corollary 4.2.1 (causally ordered communication) in Section 4, and Appendix D on causally ordered MSCs of arXiv:2308.10578v1 (the copy read), <https://arxiv.org/abs/2308.10578v1>.
