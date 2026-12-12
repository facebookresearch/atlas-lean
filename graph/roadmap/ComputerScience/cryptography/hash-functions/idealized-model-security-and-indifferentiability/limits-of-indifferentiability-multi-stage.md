# Indifferentiability does not compose for multi-stage games

Ristenpart, Shacham and Shrimpton showed that indifferentiability does not guarantee security for multi-stage games, giving a natural hash-based protocol secure with a random oracle but broken by indifferentiable Merkle–Damgård constructions.

**Theorem (Ristenpart–Shacham–Shrimpton, 2011).** (a) There is a multi-stage security game (a hash-based proof-of-storage protocol in which an adversary is split into stages that cannot share state) that is secure when the hash function is a random oracle, but insecure when the random oracle is replaced by any of several constructions that are indifferentiable from a random oracle, including prefix-free and chop Merkle–Damgård with an ideal compression function. (b) Replacement of an ideal primitive $\mathcal{F}$ by a construction $C^{\mathcal{G}}$ preserves security for all games, including multi-stage ones, if and only if $C^{\mathcal{G}}$ is reset indifferentiable from $\mathcal{F}$, a strengthening in which the simulator is stateless; reset indifferentiability is not achieved by these iterated hash constructions.

## Expansion

For (a), in the storage game the server must answer $H(M \Vert C)$ for a fresh challenge $C$ after deleting $M$; with an iterated construction it can store the short chaining value after $M$ and extend it, while with a random oracle it must store $M$. The composition theorem fails because the simulator for indifferentiability needs state shared between stages. For (b), a stateless simulator can be run independently by each stage, which restores the reduction; conversely a separating game shows necessity.

Key unstated prerequisites needed before this node is ready for formalization:

- Indifferentiability and its single-stage composition theorem.
- Multi-stage security games with non-communicating adversary stages.
- Iterated hash constructions and their chaining values.

## Depends on

- [The random oracle model](../../public-key/random-oracle-constructions/the-random-oracle-model.md)
- [Indifferentiability composition theorem](indifferentiability-composition-theorem.md)

## Proof depends on

- [The random oracle model](../../public-key/random-oracle-constructions/the-random-oracle-model.md)
- [Indifferentiability composition theorem](indifferentiability-composition-theorem.md)

## Sources

- T. Ristenpart, H. Shacham and T. Shrimpton, "Careful with Composition: Limitations of the Indifferentiability Framework", Advances in Cryptology – EUROCRYPT 2011, LNCS 6632, 487–506, [https://doi.org/10.1007/978-3-642-20465-4_27](https://doi.org/10.1007/978-3-642-20465-4_27) (main separation theorem and the reset-indifferentiability characterization).
