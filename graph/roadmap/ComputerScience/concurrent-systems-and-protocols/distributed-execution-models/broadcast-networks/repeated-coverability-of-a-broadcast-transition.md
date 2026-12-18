# Repeated coverability of a broadcast transition

An instance of *repeated coverability* (RepCover) consists of a broadcast protocol $\mathcal P=(Q,\Sigma,q_{in},T)$ and a designated broadcast $t=(q,!!a,q')\in T$. The input gives the finite sets of states, messages and transitions explicitly, together with the initial state and the choice of $t$. The population size is not an input.

The instance is positive if there exist a size $n\ge 1$, an infinite execution $C_0 C_1\cdots$ from the initial configuration of that size and one process $e\in\{1,\ldots,n\}$ such that

$$
\forall i\in\mathbb N\;\exists j>i,\qquad C_j\xrightarrow{e,t} C_{j+1}.
$$

The steps use the broadcast semantics in which every other process able to receive the message must do so. It is the same process $e$ that broadcasts along $t$ infinitely often.

## Depends on

- [Broadcast protocols and their networks](broadcast-protocols-and-their-networks.md)

## Proof depends on

None.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, [*Wait-Only Broadcast Protocols Are Easier to Verify*](https://doi.org/10.4230/LIPIcs.MFCS.2025.53), MFCS 2025, LIPIcs 345, §2, pp. 53:3–53:4, Definition 2.1, network semantics and the RepCover input and question.
- The same authors, [*Wait-Only Broadcast Protocols are Easier to Verify*](https://arxiv.org/abs/2506.22144v1), arXiv:2506.22144v1 (2025), §§2.1–2.2, Definition 2.1 and Repeated Coverability.
