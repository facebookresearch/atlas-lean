# Repeated coverability for Wait-Only broadcast protocols is in EXPSPACE

Restrict repeated coverability of a broadcast transition to Wait-Only protocols whose initial state has no outgoing reception. The problem belongs to EXPSPACE: a deterministic algorithm decides it in space $2^{p(m)}$ for some polynomial $p$, where $m$ is the length of the explicit description of the protocol and the designated broadcast transition.

## Depends on

- [Broadcast protocols and their networks](broadcast-protocols-and-their-networks.md)
- [Repeated coverability of a broadcast transition](repeated-coverability-of-a-broadcast-transition.md)
- [The class EXPSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

None.

## Expansion

The proof still needs the reduction to repeated visits to a designated location in a vector addition system with states, the space bound for that problem and the conversion from nondeterministic to deterministic exponential space. The source proves the bound for protocols without broadcast self-loops. Its Remark 2.4 replaces each self-loop $(q, !!a, q)$ by $(q, !!a, p_q)$ and $(p_q, !!b, q)$, with a fresh state $p_q$ and a fresh message $b$; the proof also needs that this keeps the protocol Wait-Only and does not change the answer.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, [*Wait-Only Broadcast Protocols Are Easier to Verify*](https://doi.org/10.4230/LIPIcs.MFCS.2025.53), MFCS 2025, LIPIcs 345, §2, pp. 53:3–53:4 (Wait-Only restriction, initial state, RepCover and Remark 2.4 on broadcast self-loops), §5, p. 53:15 (Theorems 5.1 and 5.2 and the construction between them).
