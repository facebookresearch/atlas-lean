# Balancing of deconfined global types is undecidable

No algorithm decides whether a type configuration, a regular deconfined global type together with a finite queue of pending messages, is balanced. The same holds for weak balancing. The proof encodes the non-acceptance problem of queue machines.

**Theorem (Dagnino, Giannini and Dezani-Ciancaglini).** The following problem is undecidable: given a regular global type $\mathsf{G}$ (presented by a finite system of equations) and a message queue $\mathcal{M}$, does $\vdash \mathsf{G} \parallel \mathcal{M}$ hold, that is, is the type configuration $\mathsf{G} \parallel \mathcal{M}$ balanced?

The paper states that the proof adapts to weak balancing by deleting the readability side conditions, so weak balancing is undecidable as well.

## Depends on

- [Balanced type configurations of deconfined global types](balanced-global-type-configurations.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Queue machines](queue-machine.md)
- [Encoding queue-machine configurations as deconfined global types with queues](queue-machine-global-type-encoding.md)
- [Diverging queue-machine configurations encode to balanced configurations](divergent-queue-machines-balance.md)
- [Queue-machine steps preserve balancing of the encoding](queue-steps-preserve-encoded-balance.md)

## Expansion

The [queue-machine definition](queue-machine.md) specifies the initial configuration and the deterministic pop-and-append step, which is defined exactly when the queue is nonempty. The [encoding](queue-machine-global-type-encoding.md) constructs one input branch per queue symbol and one output per appended symbol, with the same two distinct participants serving as sender and receiver throughout.

The starting decision problem is queue-machine acceptance: for a finite word $\gamma\in\Sigma^*$, does the run from $(s,\gamma\triangleleft)$ reach $(q,\varepsilon)$ for some $q\in Q$? This is the acceptance condition of Definition 5.2. A separate prerequisite is the undecidability of acceptance via Turing completeness of queue machines; Section 5 cites that fact rather than proving it. Non-acceptance is also undecidable, since a decider for it could be complemented to decide acceptance.

Theorem 5.3 establishes that $M$ does not accept $\gamma$ if and only if $\mathsf{G}_s\parallel\widehat{\gamma\triangleleft}$ is balanced. Non-acceptance gives an infinite run, and [Lemma 5.4](divergent-queue-machines-balance.md) gives balancing for its encoding. For the converse, the remaining successor assertion is Lemma 5.6: a balanced state encoding cannot have an empty queue, since its outer input needs a matching head message. Totality of the transition function then gives a machine step, and [Lemma 5.5](queue-steps-preserve-encoded-balance.md) gives balancing at its successor. Iterating these two facts yields an infinite run. This initial-configuration equivalence and the effective finite encoding give the reduction from non-acceptance in Corollary 5.7. The remark after that corollary adapts the argument to weak balancing by dropping the readability checks in the divergence and step-preservation proofs; the weak input rule still requires a matching head message.

## Sources

- Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini, "Deconfined Global Types for Asynchronous Sessions", Logical Methods in Computer Science 19(1), Article 3, 2023, <https://doi.org/10.46298/lmcs-19(1:3)2023>; Corollary 5.7 (balancing is undecidable), Theorem 5.3 (the reduction), Definitions 5.1 and 5.2 (queue machines and acceptance) and the remark after Corollary 5.7 (weak balancing) of arXiv:2111.11984v6, <https://arxiv.org/abs/2111.11984v6>.
