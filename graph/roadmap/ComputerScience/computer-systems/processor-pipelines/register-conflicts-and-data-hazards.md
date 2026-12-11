# Register conflicts and data hazards

Two statement occurrences conflict when one writes a register the other reads or writes. For an earlier statement $b$ and a later statement $c$, the three cases are the read-after-write, write-after-read and write-after-write hazards.

**Operations.** Consider a program segment whose statements are register assignments $i \leftarrow F_h(j,k)$ (a function $F_h$ of registers $j,k$ stored into register $i$), tests $\text{if } G_h(j) \text{ then goto } s'$, unconditional jumps, and exits; a load is modelled as an assignment with no register arguments. Following Keller, an *operation* is a statement form with specific indices $h, i, j, k$, such as $i \leftarrow F_h(j,k)$ for particular $h, i, j, k$, and each statement of the segment is an *instance* of an operation; operations that correspond to tests are *decisions*. The *domain* $D(b)$ of an operation $b$ is the set of registers it reads and its *range* $R(b)$ the set it writes: if $b$ is an instance of $i \leftarrow F_h(j,k)$, then $D(b) = \{j,k\}$ and $R(b) = \{i\}$; if $b$ is an instance of a test of $G_h(j)$, then $D(b) = \{j\}$ and $R(b) = \varnothing$. A statement has the domain and range of its operation.

**Conflict.** Let $b=s_i$ and $c=s_j$ be statement occurrences at distinct positions $i\ne j$ in the segment. Their domains and ranges are those of the operations they instantiate. The statements *conflict* exactly when

$$R(b) \cap D(c) \neq \varnothing \quad\text{or}\quad R(c) \cap D(b) \neq \varnothing \quad\text{or}\quad R(b) \cap R(c) \neq \varnothing .$$

Two occurrences can conflict even if their text is identical. If consecutive statements both say $r_1 \leftarrow F_h(r_1,r_2)$, both read and write $r_1$: the second reads the first's result, and both write the same destination. Thus the first precedes the second.

The conflict test is symmetric. Given the serial order $s_1, s_2, \dots, s_k$ of the statements of the segment, put $P(s_i, s_j)$ when $i < j$ and $s_i, s_j$ conflict; the *precedes* relation is the transitive closure of $P$: $s_i$ precedes $s_j$ when a chain of at least two statement occurrences $s_i = s_{i_1}, s_{i_2}, \dots, s_{i_t} = s_j$ with $i_1 < i_2 < \dots < i_t$ has each consecutive pair in conflict.

**Hazard names.** For $b$ before $c$ in program order:

- $R(b) \cap D(c) \neq \varnothing$ is a *read-after-write* (RAW) hazard: a value may flow from $b$ to $c$. For a register $r$ in it, $c$ has a *true dependence* on $b$ for that operand, and must read the value $b$ writes into $r$, exactly when $b$ is the last statement before $c$ on the executed path that writes $r$. Otherwise $c$ reads $r$ from the last writer of $r$ before $c$, which comes after $b$, and the precedes relation orders $b$ before $c$ through that writer.
- $D(b) \cap R(c) \neq \varnothing$ is a *write-after-read* (WAR) hazard: $c$ may not overwrite the register before $b$ has read the old value.
- $R(b) \cap R(c) \neq \varnothing$ is a *write-after-write* (WAW) hazard: the two updates must appear to happen in program order.

WAR and WAW hazards are *artificial dependences*: they come from reusing a storage name, not from the flow of values.

*Example.* Smith and Sohi's Fig. 2 shows the loop segment `move r3,r7`; `lw r8,(r3)`; `add r3,r3,4`; `lw r9,(r3)`; `ble r8,r9,L3` (from the sort loop of their Fig. 1). They name three hazards on `r3`: a RAW hazard from the `move` to the first `lw` and to the `add`, which read the value the `move` writes; a WAW hazard between the `move` and the `add`, which both write `r3`; and a WAR hazard between the first `lw`, which reads `r3`, and the later `add`, which overwrites it. By the same definitions the second `lw` reads the value of `r3` written by the `add` (a RAW hazard), and the `ble` reads `r8` and `r9` from the two loads. The pairwise test also flags a RAW hazard between the `move` and the second `lw`, but it is not a true dependence: the intervening `add` is the last writer of `r3` before the second `lw`, so the value the second `lw` reads comes from the `add`, and the precedes relation orders the `move` before the second `lw` through it.

*Boundaries.* The definition concerns registers named explicitly by the instructions; dependences through memory addresses, which are known only at run time, and control dependences on branches are separate matters. Keller's model also assumes (Assumptions 2 and 3) that no nontrivial relations hold between different functions or tests, and that no two instructions compute or test identical values.

## Remarks

The exchange result is stated on its own page, [Non-conflicting operations may execute in either order](non-conflicting-operations-may-execute-in-either-order.md). Keller shows that absence of conflict suffices to execute a pair in either order. In the unbuffered model on p. 180, he **assumes** that absence of conflict is also necessary for concurrent or either-order execution equivalent to serial execution. Under that assumption the scheduler preserves the program order of conflicting pairs, hence also their transitive closure. Two statements that do not conflict may still be ordered through intermediate ones. Without the assumption, a particular pair of conflicting statements may happen to commute, for instance when a store writes the value already present.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. M. Keller, "Look-ahead processors", *ACM Computing Surveys* 7(4) (December 1975), 177–195, doi:[10.1145/356654.356657](https://doi.org/10.1145/356654.356657); open copy on a University of Illinois course page: <https://courses.grainger.illinois.edu/ece511/Fa2003/papers/Keller.1975.CSUR.pdf>. Statement forms (p. 179); section "Theoretical Basis": operations as statements with specific indices, statements as instances of operations, and decisions (p. 179); Assumptions 1–3 (p. 180); domain and range registers and the definition of conflict(b, c) (p. 180); the precedes relation as the transitive closure of P over the serial ordering of statements (pp. 180–181, Figs. 3–4 on p. 181).
- J. E. Smith and G. S. Sohi, "The microarchitecture of superscalar processors", *Proceedings of the IEEE* 83(12) (1995), 1609–1624, doi:[10.1109/5.476078](https://doi.org/10.1109/5.476078); open author copy (accepted manuscript dated 20 August 1995, section numbering as in the journal): <https://jes.ece.wisc.edu/papers/superscalar.pdf>. Section 2 ("Program Representation, Dependences and Parallel Execution"): true dependences as RAW hazards, artificial dependences from WAR and WAW hazards; Fig. 1(b) (the assembly sort loop, manuscript p. 4) and Fig. 2 with its discussion (the segment from `move r3,r7` to `ble r8,r9,L3`, the RAW hazard from the `move` to the first `lw` and the `add`, the WAW hazard between the `move` and the `add`, and the WAR hazard between the first `lw` and the `add`, manuscript p. 5).
