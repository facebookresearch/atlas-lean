# Synchronizability of communicating finite-state machines is undecidable

It is undecidable whether a system of communicating finite-state machines with peer-to-peer FIFO channels is synchronizable, and also whether it is language synchronizable; the reduction produces systems of three peers.

**Theorem.** The following problems are undecidable. Input: a message set and a system $\mathcal{S}$ of communicating finite-state machines with peer-to-peer FIFO channels. Questions: is $\mathcal{S}$ [synchronizable](synchronizability-of-communicating-machines.md) ($\mathit{sTr}_0(\mathcal{S}) = \mathit{sTr}(\mathcal{S})$)? Is $\mathcal{S}$ language synchronizable ($\mathit{sTr}^{w}_0(\mathcal{S}) = \mathit{sTr}^{w}(\mathcal{S})$)? The source establishes both for systems of three peers.

## Depends on

- [Synchronizability of communicating machines](synchronizability-of-communicating-machines.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The message reception problem for FIFO automata is undecidable](message-reception-problem-for-fifo-automata-is-undecidable.md)

## Expansion

- Define FIFO automata over a finite message alphabet (Finkel and Lozes, 2023, Section 3.1).
- Define the traces of a FIFO automaton (Finkel and Lozes, 2023, Section 3.1).
- Define the stable traces of a FIFO automaton (Finkel and Lozes, 2023, Section 3.1).
- Define, for a FIFO automaton $\mathcal{A}$ and a message $m$ in its alphabet, the three-peer communicating system $\mathcal{S}''_{\mathcal{A},m}$ (Finkel and Lozes, 2023, Sections 3.2–3.4).
- Prove that for every FIFO automaton $\mathcal{A}$ and every message $m$ in its alphabet, $\mathcal{S}''_{\mathcal{A},m}$ is not [language synchronizable](synchronizability-of-communicating-machines.md) if and only if there is a trace $\tau$ of $\mathcal{A}$ such that $\tau\cdot ?m$ is a trace of $\mathcal{A}$ (Finkel and Lozes, 2023, Lemma 3.11).
- Prove that for every FIFO automaton $\mathcal{A}$ whose only stable trace is the empty trace and every message $m$ in its alphabet, $\mathcal{S}''_{\mathcal{A},m}$ is not [synchronizable](synchronizability-of-communicating-machines.md) if and only if there is a trace $\tau$ of $\mathcal{A}$ such that $\tau\cdot ?m$ is a trace of $\mathcal{A}$ (Finkel and Lozes, 2023, Lemma 3.13).

## Sources

- Alain Finkel and Etienne Lozes, "Synchronizability of communicating finite state machines is not decidable", *Logical Methods in Computer Science* 19(4), article 33, 2023, <https://doi.org/10.46298/lmcs-19(4:33)2023>; read as arXiv:1702.07213v7, <https://arxiv.org/abs/1702.07213v7>, the journal version: Theorem 3.14 and its proof, Definition 3.1 and Lemma 3.3 (message reception), and the summary of contributions in Section 1.
