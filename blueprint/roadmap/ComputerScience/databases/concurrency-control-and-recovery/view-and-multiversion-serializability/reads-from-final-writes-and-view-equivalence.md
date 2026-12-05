# Reads-from relation, final writes, and view equivalence of schedules

Two transaction schedules over the same operations are view equivalent if every read sees the value produced by the same write and every data item receives the same final write, defining the semantic class of view-serializable schedules.

Let $S$ be a finite schedule of read operations $r_i[x]$ and write operations $w_i[x]$ executed by a finite set of committed transactions $\mathcal{T} = \{T_1, \dots, T_n\}$ over data items $x \in \mathcal{X}$. Following Papadimitriou's standard transaction model, assume each transaction $T_i$ performs at most one read $r_i[x]$ and at most one write $w_i[x]$ on each item $x$, and does not read $x$ after writing $x$ (so no self-reads occur). Augment $S$ to $\hat{S} = T_0 \cdot S \cdot T_\infty$, where an initial transaction $T_0$ writes every item $x \in \mathcal{X}$ before $S$ and a final transaction $T_\infty$ reads every item $x \in \mathcal{X}$ after $S$.

- **Reads-from relation.** Transaction $T_j$ *reads $x$ from* $T_i$ in $S$ ($i \ne j$), written $(T_i, x, T_j) \in \mathrm{RF}(S)$, if $w_i[x]$ precedes $r_j[x]$ in $\hat{S}$ and no other write $w_k[x]$ occurs strictly between $w_i[x]$ and $r_j[x]$.
- **Final writes.** Transaction $T_i$ performs the *final write* of $x$ in $S$ if $(T_i, x, T_\infty) \in \mathrm{RF}(S)$ (equivalently, $w_i[x]$ is the last write to $x$ in $\hat{S}$).
- **View equivalence and view serializability.** Two schedules $S_1, S_2$ over the same set of operations are *view equivalent*, written $S_1 \equiv_v S_2$, if $\mathrm{RF}(S_1) = \mathrm{RF}(S_2)$ (capturing identical initial reads, identical inter-transaction reads-from pairs, and identical final writes). A schedule $S$ is *view serializable* ($S \in \mathrm{VSR}$) if it is view equivalent to some [serial schedule](../../conflict-serializability/is-serial.md) over $\mathcal{T}$ (matching [view serializability feasibility](../../../../TheoryOfComputation/not-yet-classified/part-05/part-02/view-serializability/view-serializability-feasible.md)).

## Depends on

- [Serial schedule](../../conflict-serializability/is-serial.md)
- [Conflict equivalence](../../conflict-serializability/conflict-equiv.md)
- [View Serializability Feasible](../../../../TheoryOfComputation/not-yet-classified/part-05/part-02/view-serializability/view-serializability-feasible.md)

## Proof depends on

- [Serial schedule](../../conflict-serializability/is-serial.md)
- [Conflict equivalence](../../conflict-serializability/conflict-equiv.md)

## Sources

- C. H. Papadimitriou, "The Serializability of Concurrent Database Updates", *Journal of the ACM* 26(4):631–653, 1979, [doi:10.1145/322154.322158](https://doi.org/10.1145/322154.322158), Section 2.
- G. Weikum and G. Vossen, *Transactional Information Systems: Theory, Algorithms, and the Practice of Concurrency Control and Recovery*, Morgan Kaufmann, 2002, Section 3.7.1.
