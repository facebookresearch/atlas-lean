# Conflict serializability strictly implies view serializability

Every conflict-serializable schedule is view serializable, and the inclusion $\mathrm{CSR} \subsetneq \mathrm{VSR}$ is strict: a three-transaction schedule with blind writes is view equivalent to a serial schedule despite having a cyclic conflict precedence graph.

For finite schedules over committed standard transactions (each transaction reading and writing each item at most once, with no read after an own write):

**1. Inclusion ($\mathrm{CSR} \subseteq \mathrm{VSR}$).** If two schedules $S_1$ and $S_2$ are [conflict equivalent](../../conflict-serializability/conflict-equiv.md), then they are [view equivalent](reads-from-final-writes-and-view-equivalence.md). Hence every [conflict-serializable schedule](../../conflict-serializability/conflict-serializable.md) is view serializable.

**2. Strict separation ($\mathrm{CSR} \ne \mathrm{VSR}$).** The three-transaction schedule

$$
S^* = r_1[x]\; w_2[x]\; w_1[x]\; w_3[x]
$$

is view serializable (view equivalent to the serial schedule $T_1 \cdot T_2 \cdot T_3$) yet is not conflict serializable.

## Proof sketch

- **Proof of (1).** Conflict equivalence preserves the relative order of every pair of conflicting operations on every item $x$ (all read–write, write–read, and write–write pairs). Hence for each read $r_j[x]$, the set of writes to $x$ preceding $r_j[x]$ and their mutual order are identical in $S_1$ and $S_2$, so the latest write before $r_j[x]$ is unchanged; likewise the last write to $x$ is unchanged. Therefore $\mathrm{RF}(S_1) = \mathrm{RF}(S_2)$, so $S_1 \equiv_v S_2$.
- **Proof of (2).** In $S^* = r_1[x]\,w_2[x]\,w_1[x]\,w_3[x]$, the [precedence graph](../../conflict-serializability/precedence-graph.md) contains the edge $T_1 \to T_2$ (from $r_1[x]$ before $w_2[x]$) and the edge $T_2 \to T_1$ (from $w_2[x]$ before $w_1[x]$), forming a $2$-cycle; by [the serializability theorem](../../conflict-serializability/conflict-serializable-iff-is-acyclic.md), $S^* \notin \mathrm{CSR}$. However, in both $S^*$ and the serial schedule $T_1 \cdot T_2 \cdot T_3 = r_1[x]\,w_1[x]\,w_2[x]\,w_3[x]$, transaction $T_1$ reads $x$ from the initial transaction $T_0$ and transaction $T_3$ performs the final write of $x$, so $\mathrm{RF}(S^*) = \mathrm{RF}(T_1 \cdot T_2 \cdot T_3)$ and $S^* \in \mathrm{VSR}$.

## Depends on

- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)
- [Conflict-serializable schedule](../../conflict-serializability/conflict-serializable.md)
- [The serializability theorem](../../conflict-serializability/conflict-serializable-iff-is-acyclic.md)

## Proof depends on

- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)
- [Conflict equivalence](../../conflict-serializability/conflict-equiv.md)
- [The serializability theorem](../../conflict-serializability/conflict-serializable-iff-is-acyclic.md)

## Sources

- G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002, Section 3.8.
- C. H. Papadimitriou, "The Serializability of Concurrent Database Updates", *Journal of the ACM* 26(4):631–653, 1979, [doi:10.1145/322154.322158](https://doi.org/10.1145/322154.322158), Section 2.
