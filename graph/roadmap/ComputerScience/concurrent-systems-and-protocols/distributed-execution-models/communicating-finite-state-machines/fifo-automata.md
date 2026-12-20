# FIFO automata and their traces

Let $\Sigma$ be a finite message alphabet and put $\operatorname{Act}(\Sigma)=\{!a,?a\mid a\in\Sigma\}$, where $!a$ is the action of sending $a$ and $?a$ the action of receiving $a$. A *FIFO automaton* over $\Sigma$ is a finite-state [automaton](mailbox-systems-of-communicating-automata/automaton.md) $\mathcal{A}=(Q,\operatorname{Act}(\Sigma),\delta,q_0)$ in which every state is accepting: $Q$ is a finite set of states, $q_0\in Q$ is the initial state and $\delta\subseteq Q\times\operatorname{Act}(\Sigma)\times Q$ is the transition relation. Its actions operate on a single unbounded first-in first-out queue of letters of $\Sigma$.

A *configuration* of $\mathcal{A}$ is a pair $(q,w)\in Q\times\Sigma^*$ of a state and a queue content, and the initial configuration is $(q_0,\varepsilon)$, where $\varepsilon$ is the empty word. A [transition](mailbox-systems-of-communicating-automata/transition.md) $(q,!a,q')\in\delta$ leads from $(q,w)$ to $(q',wa)$ for every $w\in\Sigma^*$, adding $a$ at the end of the queue, and a transition $(q,?a,q')\in\delta$ leads from $(q,aw)$ to $(q',w)$, removing $a$ from its front. A *trace* of $\mathcal{A}$ is a finite word $\tau\in\operatorname{Act}(\Sigma)^*$ that labels a sequence of such steps starting at the initial configuration, and $\operatorname{Tr}(\mathcal{A})$ is the set of traces. A configuration $(q,w)$ is *stable* if $w=\varepsilon$, and a trace is *stable* if it leads from the initial configuration to a stable configuration.

FIFO machines in the sense of Bollig, Finkel and Suresh have no accepting states and may have several channels; one with a single channel becomes a FIFO automaton in this sense when every state is declared accepting.

## Depends on

- [Automaton](mailbox-systems-of-communicating-automata/automaton.md)
- [Transition](mailbox-systems-of-communicating-automata/transition.md)

## Proof depends on

None.

## Sources

- Alain Finkel and Etienne Lozes, "Synchronizability of communicating finite state machines is not decidable", *Logical Methods in Computer Science* 19(4), article 33, 2023, <https://doi.org/10.46298/lmcs-19(4:33)2023>; arXiv:1702.07213v7, <https://arxiv.org/abs/1702.07213v7>, the journal version: Section 3.1, the paragraph before Definition 3.1, which extends to FIFO automata the configurations, traces and stability of Sections 2.2 and 2.3.
- Benedikt Bollig, Alain Finkel and Amrita Suresh, *Bounded Reachability Problems are Decidable in FIFO Machines*, Logical Methods in Computer Science 18(1), article 19, 2022, <https://doi.org/10.46298/lmcs-18(1:19)2022>; Section 2, Definition 2.2 (FIFO machines), read in arXiv:2105.06723v4.
