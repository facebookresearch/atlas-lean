# Turing machine termination reduces to model checking artifact-centric multi-agent systems

Every Turing machine with a fixed input can be simulated by an artifact-centric multi-agent system in which termination of the machine becomes the truth of a first-order temporal-epistemic formula; this reduces the halting problem to model checking such systems.

For every Turing machine $T$ and every input $I$ on its tape there is an [artifact-centric multi-agent system](artifact-centric-multi-agent-systems.md) $\mathcal{P}_{T,I}$ over a countably infinite interpretation domain, with computable protocol functions and a computable transition function, together with an [FO-CTLK](first-order-ctlk-over-artifact-centric-mas.md) sentence $\varphi$ expressing termination, such that $\mathcal{P}_{T,I} \models \varphi$ exactly when $T$ halts on $I$, and $\mathcal{P}_{T,I}$ and $\varphi$ are obtained effectively from $T$ and $I$.

## Depends on

- [Artifact-centric multi-agent systems](artifact-centric-multi-agent-systems.md)
- [First-order CTLK over artifact-centric multi-agent systems](first-order-ctlk-over-artifact-centric-mas.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

This page becomes ready once these steps are stated:

- Define $\mathcal{P}_{T,I}$: the environment's schema, whose relations over the infinite domain store the tape, the initial global state that encodes the input $I$, and the protocol and transition function that perform one step of $T$.
- Prove that every step of $\mathcal{P}_{T,I}$ either performs one step of $T$ on the encoded configuration or changes nothing.
- Prove that the global states reachable from the initial state of $\mathcal{P}_{T,I}$ are exactly the encodings of the configurations $T$ reaches from $I$.
- Give an FO-CTLK sentence $\varphi$ that holds in a system with these reachable states exactly when one of them encodes a halting configuration.
- Prove that the protocol functions and the transition function of $\mathcal{P}_{T,I}$ are computable, and that $\mathcal{P}_{T,I}$ and $\varphi$ are computed from $T$ and $I$.

The construction can follow the Turing machine simulation of Deutsch, Sui and Vianu (2007, Theorem 4.10), to which the source refers.

## Sources

- Francesco Belardinelli, Alessio Lomuscio and Fabio Patrizi, "Verification of Agent-Based Artifact Systems", Journal of Artificial Intelligence Research 51, pp. 333–376, 2014, <https://doi.org/10.1613/jair.4424>; read in its open-access copy at <https://jair.org/index.php/jair/article/download/10910/26015>; the proof sketch of Theorem 2.11 in Section 2.3, p. 344, which states the simulation and the reduction without proof and refers to Deutsch, Sui and Vianu (2007, Theorem 4.10) for a similar detailed construction; that $\varphi$ is a sentence and that $\mathcal{P}_{T,I}$ and $\varphi$ are obtained effectively are added here.
