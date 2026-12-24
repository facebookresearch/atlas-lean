# Synchronization is undecidable for wait-only non-blocking rendez-vous protocols

For networks of any number of identical processes communicating by rendez-vous with non-blocking requests, it is undecidable whether some initial number of processes can reach a configuration with every process in the final state. This holds already for wait-only protocols, where each state either only sends and acts internally or only receives.

**Theorem.** The synchronization problem is undecidable for [rendez-vous protocols with non-blocking semantics](rendez-vous-protocols-non-blocking.md): there is no algorithm that, given a rendez-vous protocol $\mathcal{P} = (Q, \Sigma, q_{in}, q_f, T)$, decides whether there are an initial configuration $C_0$ and a configuration $C_f$ with all processes in $q_f$ such that $C_0 \to^* C_f$ under the non-blocking semantics. The problem stays undecidable when the input is restricted to wait-only protocols.

## Depends on


- [Rendez-vous protocols with non-blocking semantics](rendez-vous-protocols-non-blocking.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Wait-only rendez-vous protocols](wait-only-rendez-vous-protocol.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [An incorrect zero test prevents synchronization](rendez-vous-zero-test-soundness.md)
- [At most one witness can finish in a synchronizing execution](rendez-vous-witness-uniqueness.md)

## Expansion

The machine-side prerequisite is undecidability of exact reachability from $(\ell_0,0,0)$ to $(\ell_f,0,0)$ in a two-counter machine with no outgoing transitions at $\ell_f$. The reduction from two-counter universality must show how to empty both counters before entering the terminal location without introducing a spurious accepting execution.

The zero-test lemma rules out testing a positive counter in a synchronizing execution, and the witness lemma gives a bound of one on the total number of witness completion steps. To complete the protocol reduction, verify that the initialization handshake pairs each entry into the machine's control graph with a witness, so that at most one process can simulate the machine in a synchronizing execution. Verify that the acknowledged increment and decrement gadgets move counter units from $0_i$ to $1_i$ and from $1_i$ to $\ell_f$, respectively, and that synchronization requires every incremented unit to be decremented. Prove both directions: a machine execution reaching $(\ell_f,0,0)$ yields a synchronizing protocol execution for some finite initial population, and every synchronizing protocol execution yields a machine execution reaching $(\ell_f,0,0)$. Check the active and waiting partition for the entire constructed protocol.

The contrasting configuration-coverability bounds are separate results: EXPSPACE-completeness for general non-blocking rendez-vous protocols (Theorem 4.2) and polynomial-time decidability for wait-only protocols (Theorem 5.6).

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, "Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, Leibniz International Proceedings in Informatics 279, article 7, pp. 7:1–7:17, 2023, doi:[10.4230/LIPIcs.CONCUR.2023.7](https://doi.org/10.4230/LIPIcs.CONCUR.2023.7); read in arXiv:2307.04546v1 ([arXiv](https://arxiv.org/abs/2307.04546v1)): Theorem 6.1 of that version, with the reduction and its Figures 14–17 in Section 6.
