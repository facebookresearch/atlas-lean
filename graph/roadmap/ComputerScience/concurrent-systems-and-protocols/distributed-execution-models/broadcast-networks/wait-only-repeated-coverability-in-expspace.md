# Repeated coverability for Wait-Only broadcast protocols is in EXPSPACE

Restrict repeated coverability of a broadcast transition to Wait-Only protocols whose initial state has no outgoing reception. The problem belongs to EXPSPACE: a deterministic algorithm decides it in space $2^{p(m)}$ for some polynomial $p$, where $m$ is the length of the explicit description of the protocol and the designated broadcast transition.

## Depends on

- [Broadcast protocols and their networks](broadcast-protocols-and-their-networks.md)
- [Repeated coverability of a broadcast transition](repeated-coverability-of-a-broadcast-transition.md)
- [The class EXPSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

- [From Wait-Only repeated coverability to repeated visits to a tagged location](wait-only-tagged-location-reduction.md)
- The nondeterministic space bound for repeated visits to one location in a vector addition system with states (Theorem 5.1).
- [Nondeterministic space classes](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nspace.md)
- [Deterministic space classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dspace.md)
- Elimination of nondeterminism at exponential space bounds ($\mathrm{NEXPSPACE}=\mathrm{EXPSPACE}$).

## Expansion

The proof still needs to account for the tagged locations in the size estimates of Remark 3.7 and apply Theorem 5.1 to a guessed tagged location, starting with zero counters. The final conversion needed is $\mathrm{NEXPSPACE}=\mathrm{EXPSPACE}$, where the left side allows nondeterministic space $2^{p(m)}$ for a polynomial $p$.

The source proves the bound for protocols without broadcast self-loops. Its Remark 2.4 replaces each self-loop $(q, !!a, q)$ by $(q, !!a, p_q)$ and $(p_q, !!b, q)$, with a fresh state $p_q$ and a fresh message $b$; the proof also needs that this keeps the protocol Wait-Only and does not change the answer.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, [*Wait-Only Broadcast Protocols Are Easier to Verify*](https://doi.org/10.4230/LIPIcs.MFCS.2025.53), MFCS 2025, LIPIcs 345, §2, pp. 53:3–53:4 (Wait-Only restriction, initial state, RepCover and Remark 2.4 on broadcast self-loops), §3.2, p. 53:9 (Remark 3.7 on the size of the simulation), §5, p. 53:15 (Theorems 5.1 and 5.2, the tagged construction and the exponential-space conversion immediately before Theorem 5.2).
