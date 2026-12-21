# Synchronizability of communicating finite-state machines is undecidable

It is undecidable whether a system of communicating finite-state machines with peer-to-peer FIFO channels is synchronizable, and also whether it is language synchronizable; the reduction produces systems of three peers.

**Theorem.** The following problems are undecidable. Input: a message set and a system $\mathcal{S}$ of communicating finite-state machines with peer-to-peer FIFO channels. Questions: is $\mathcal{S}$ [synchronizable](synchronizability-of-communicating-machines.md) ($\mathit{sTr}_0(\mathcal{S}) = \mathit{sTr}(\mathcal{S})$)? Is $\mathcal{S}$ language synchronizable ($\mathit{sTr}^{w}_0(\mathcal{S}) = \mathit{sTr}^{w}(\mathcal{S})$)? The source establishes both for systems of three peers.

## Depends on

- [Synchronizability of communicating machines](synchronizability-of-communicating-machines.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The message reception problem for FIFO automata is undecidable](message-reception-problem-for-fifo-automata-is-undecidable.md)
- [FIFO automata and their traces](fifo-automata.md)
- [Automaton](mailbox-systems-of-communicating-automata/automaton.md)
- [Transition](mailbox-systems-of-communicating-automata/transition.md)

## Expansion

The proof reduces the message reception problem for FIFO automata, finite automata that enqueue and dequeue on a single FIFO queue: given such an automaton $\mathcal{A}$ and a message $m$, is there a trace $\tau$ with $\tau \cdot ?m$ a trace of $\mathcal{A}$? This problem is undecidable (Lemma 3.3 of the source, proved from the undecidability of tiling problems in the style of Lewis and Papadimitriou). A FIFO automaton is simulated by a system of three peers whose communication is constrained enough that the system is (language) synchronizable iff $m$ is never received in $\mathcal{A}$. Three peers are needed by this proof: synchronizability forces commutations of sends and receives that prevent a synchronizable two-peer system from simulating a FIFO automaton, and synchronizability of two-peer systems is decidable. For oriented rings, synchronizability coincides with $1$-synchronizability and is decidable (Section 4). A good expansion links a page for the undecidability of the message reception problem for FIFO automata (Lemma 3.3 of the source).

- Define, for a [FIFO automaton](fifo-automata.md) $\mathcal{A}=(Q,\operatorname{Act}(\Sigma),\delta,q_0)$, the [message set](synchronizability-of-communicating-machines.md) $M_\Sigma=\langle\Sigma_M,3,\mathrm{src},\mathrm{dst}\rangle$ with $\Sigma_M=\{a^{i\to j}\mid a\in\Sigma,\ (i,j)\in\{(1,2),(1,3),(2,3),(3,1),(3,2)\}\}$, $\mathrm{src}(a^{i\to j})=i$ and $\mathrm{dst}(a^{i\to j})=j$ (Finkel and Lozes, 2023, arXiv:1702.07213v7, Section 3.2).
- Define the peer $P_1$ of $\mathcal{A}$ as the [automaton](mailbox-systems-of-communicating-automata/automaton.md) with states $Q\uplus\{q_t\mid t\in\delta\}$, initial state $q_0$ and [transitions](mailbox-systems-of-communicating-automata/transition.md) $(q,!a^{1\to2},q')$ for each $(q,!a,q')\in\delta$, and $(q,!a^{1\to3},q_t)$ and $(q_t,?a^{3\to1},q')$ for each $t=(q,?a,q')\in\delta$ (Finkel and Lozes, 2023, arXiv:1702.07213v7, Section 3.2).
- Define the peer $P_2$ as the automaton with states $q_{0,2}$, $q_{1,2}$ and $q_{a,1},q_{a,2}$ for $a\in\Sigma$, initial state $q_{0,2}$ and transitions $(q_{0,2},?a^{3\to2},q_{a,1})$, $(q_{1,2},?a^{3\to2},q_{a,1})$, $(q_{a,1},?a^{1\to2},q_{a,2})$ and $(q_{a,2},!a^{2\to3},q_{1,2})$ for $a\in\Sigma$ (Finkel and Lozes, 2023, arXiv:1702.07213v7, Section 3.2).
- Define the peer $P_3$ as the automaton with its own states $q_{0,3}$ and $q_{a,1},q_{a,2},q_{a,3}$ for $a\in\Sigma$, initial state $q_{0,3}$ and transitions $(q_{0,3},?a^{1\to3},q_{a,1})$, $(q_{a,1},!a^{3\to2},q_{a,2})$, $(q_{a,2},?a^{2\to3},q_{a,3})$ and $(q_{a,3},!a^{3\to1},q_{0,3})$ for $a\in\Sigma$ (Finkel and Lozes, 2023, arXiv:1702.07213v7, Section 3.2).
- Define, for a message $m\in\Sigma$, the peer $P_2'$ as the automaton with states $q_{0,2}$, $q'_{0,2}$, $q'_{a,1}$ for $a\in\Sigma\setminus\{m\}$ and a sink $q_\bot$, initial state $q_{0,2}$ and transitions $(q_{0,2},?a^{1\to2},q'_{0,2})$ for $a\in\Sigma$; $(q,?a^{1\to2},q)$ for $a\in\Sigma$ and every state $q\ne q_{0,2}$; $(q_{0,2},?a^{3\to2},q'_{a,1})$, $(q'_{0,2},?a^{3\to2},q'_{a,1})$ and $(q'_{a,1},!a^{2\to3},q'_{0,2})$ for $a\in\Sigma\setminus\{m\}$; and $(q,?m^{3\to2},q_\bot)$ for every state $q$ (Finkel and Lozes, 2023, arXiv:1702.07213v7, Section 3.3).
- Define the three-peer [system](synchronizability-of-communicating-machines.md) $\mathcal{S}''_{\mathcal{A},m}=(P_1,P_2\cup P_2',P_3)$ over $M_\Sigma$, where $P_2\cup P_2'$ is the automaton whose states and transitions are those of $P_2$ together with those of $P_2'$, the two sharing only their initial state $q_{0,2}$ (Finkel and Lozes, 2023, arXiv:1702.07213v7, Section 3.4).
- Prove that for every FIFO automaton $\mathcal{A}$ and every message $m$ in its alphabet, $\mathcal{S}''_{\mathcal{A},m}$ is not [language synchronizable](synchronizability-of-communicating-machines.md) if and only if there is a [trace](fifo-automata.md) $\tau$ of $\mathcal{A}$ such that $\tau\cdot ?m$ is a trace of $\mathcal{A}$ (Finkel and Lozes, 2023, arXiv:1702.07213v7, Lemma 3.11 and the proof of Theorem 3.14).
- Prove that for every FIFO automaton $\mathcal{A}$ whose only [stable trace](fifo-automata.md) is the empty trace and every message $m$ in its alphabet, $\mathcal{S}''_{\mathcal{A},m}$ is not [synchronizable](synchronizability-of-communicating-machines.md) if and only if there is a trace $\tau$ of $\mathcal{A}$ such that $\tau\cdot ?m$ is a trace of $\mathcal{A}$ (Finkel and Lozes, 2023, arXiv:1702.07213v7, Lemma 3.13 and the proof of Theorem 3.14).
- Prove that the map sending a FIFO automaton $\mathcal{A}$ and a message $m$ in its alphabet to the message set $M_\Sigma$ and the system $\mathcal{S}''_{\mathcal{A},m}$ is computable by a [multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (used without proof in Finkel and Lozes, 2023, arXiv:1702.07213v7, proof of Theorem 3.14).

## Sources

- Alain Finkel and Etienne Lozes, "Synchronizability of communicating finite state machines is not decidable", *Logical Methods in Computer Science* 19(4), article 33, 2023, <https://doi.org/10.46298/lmcs-19(4:33)2023>; read as arXiv:1702.07213v7, <https://arxiv.org/abs/1702.07213v7>, the journal version: Theorem 3.14 and its proof, Definition 3.1 and Lemma 3.3 (message reception), and the summary of contributions in Section 1.
- arXiv:1702.07213v7 (2023), read; published as *Logical Methods in Computer Science* 19(4), article 33, 2023.
